package tests

import (
	"bytes"
	"fmt"
	"net"
	"net/http"
	"net/http/httptest"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"
)

func TestHTTPDownloadReset(t *testing.T) {
	server := httptest.NewServer(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		conn, _, err := w.(http.Hijacker).Hijack()
		if err != nil {
			t.Error(err)
			return
		}
		defer conn.Close()
		if err := conn.(*net.TCPConn).SetLinger(0); err != nil {
			t.Error(err)
		}
		fmt.Fprint(conn, "HTTP/1.1 200 OK\r\nConnection: close\r\n\r\npartial")
	}))
	defer server.Close()
	vm, native := bothBackends(t, "reset", `import std.requests as r
def main() -> int:
    print(r.download("`+server.URL+`", {}, "out", 100, timeout_ms=5000))
    return 0
`)
	for _, cmd := range [][]string{vm, native} {
		c := exec.Command(cmd[0], cmd[1:]...)
		c.Dir = t.TempDir()
		path := filepath.Join(c.Dir, "out")
		if err := os.WriteFile(path, []byte("old"), 0600); err != nil {
			t.Fatal(err)
		}
		if out, err := c.CombinedOutput(); err != nil || !bytes.HasPrefix(out, []byte("Err(")) {
			t.Fatalf("%v: %v %s", cmd, err, out)
		}
		if data, err := os.ReadFile(path); err != nil || string(data) != "old" {
			t.Fatalf("reset replaced destination: %q %v", data, err)
		}
	}
}

func TestHTTPDownload(t *testing.T) {
	body := bytes.Repeat([]byte{255, 0, 1, 2}, 65536)
	server := httptest.NewServer(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		switch r.URL.Path {
		case "/echo":
			fmt.Fprintf(w, "%s:%s:%s", r.Method, r.Header.Get("X-Test"), r.Header.Get("Content-Type"))
		case "/missing":
			w.WriteHeader(404)
		case "/short":
			w.Header().Set("Content-Length", "100")
			w.Write(body[:5])
		case "/empty":
			w.WriteHeader(http.StatusNoContent)
		case "/fixed":
			w.Header().Set("Content-Length", fmt.Sprint(len(body)))
			w.Write(body)
		case "/chunked":
			if r.Header.Get("X-Test") != "ok" {
				w.WriteHeader(400)
				return
			}
			w.Header().Set("Trailer", "X-Count")
			w.(http.Flusher).Flush()
			w.Write(body)
			w.Header().Set("X-Count", "123")
		default:
			t.Errorf("unexpected request: %s", r.URL.Path)
		}
	}))
	defer server.Close()
	vm, native := bothBackends(t, "download", strings.ReplaceAll(`import std.requests as r
def main() -> int:
    h: map[str,str] = {"X-Test":"ok"}
    a = r.get_headers("URL/echo", h, timeout_ms=5000)?
    print(a.body)
    b = r.post_headers("URL/echo", "test", {"Content-Type":"text/plain"}, timeout_ms=5000)?
    print(b.body)
    print(r.get_headers("URL/", {"Host":"bad"}, timeout_ms=5000))
    print(r.get_headers("URL/", {"A":"bad\r\nvalue"}, timeout_ms=5000))
    print(r.get_headers("URL/", {"A":"1","a":"2"}, timeout_ms=5000))
    print(r.download("URL/fixed", {}, "out", 262144, timeout_ms=5000))
    print(r.download("URL/chunked", h, "other", 262144, timeout_ms=5000))
    print(r.download("URL/chunked", h, "out", 262143, timeout_ms=5000))
    print(r.download("URL/fixed", {}, "out", 1, timeout_ms=5000))
    print(r.download("URL/short", {}, "out", 100, timeout_ms=5000))
    print(r.download("URL/missing", {}, "out", 100, timeout_ms=5000))
    print(r.download("URL/empty", {}, "empty", 1, timeout_ms=5000))
    print(r.download("URL/fixed", {}, ".", 262144, timeout_ms=5000))
    print(r.download("URL/fixed", {}, "absent/out", 262144, timeout_ms=5000))
    return 0
`, "URL", server.URL))
	const want = `GET:ok:
POST::text/plain
Err(invalid request headers)
Err(invalid request headers)
Err(invalid request headers)
Ok(262144)
Ok(262144)
Err(download limit exceeded)
Err(download limit exceeded)
Err(unexpected EOF)
Err(HTTP status 404)
Ok(0)
Err(download write failed)
Err(download write failed)
`
	for _, cmd := range [][]string{vm, native} {
		c := exec.Command(cmd[0], cmd[1:]...)
		c.Dir = t.TempDir()
		if out, err := c.CombinedOutput(); err != nil || strings.ReplaceAll(string(out), "\r\n", "\n") != want {
			t.Fatalf("%v: %v %s", cmd, err, out)
		}
		for _, name := range []string{"out", "other"} {
			got, err := os.ReadFile(filepath.Join(c.Dir, name))
			if err != nil || !bytes.Equal(got, body) {
				t.Errorf("%s: %v, %d bytes", name, err, len(got))
			}
		}
		if st, err := os.Stat(filepath.Join(c.Dir, "empty")); err != nil || st.Size() != 0 {
			t.Errorf("empty download: %v, %v", st, err)
		}
		if files, err := os.ReadDir(c.Dir); err != nil || len(files) != 3 {
			t.Errorf("temporary files left: %v (%v)", files, err)
		}
	}
}
