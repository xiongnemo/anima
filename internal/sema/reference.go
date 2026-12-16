package sema

import (
	"fmt"
	"strings"

	"github.com/xiongnemo/anima/internal/ast"
)

// StandardCalls exposes the checker's intrinsic call table for documentation.
// Calls whose type depends on their arguments need a generic signature in the
// reference; for those, only the name is returned.
func (info *ProgramInfo) StandardCalls() (map[string]string, error) {
	c := checker{info: info}
	calls := make(map[string]string)
	for name := range calledByName {
		calls["prelude."+name] = ""
	}
	for name := range stageShapes {
		calls["std.fp."+name] = ""
	}
	for key, sig := range stdSigs {
		i := strings.LastIndexByte(key, '.')
		owner, name := key[:i], key[i+1:]
		switch key {
		case "std.concurrent.Mutex", "std.concurrent.parallel_map", "std.json.decode", "std.requests.gather",
			"conc.ThreadPool.submit", "conc.Mutex.with_lock":
			calls[key] = ""
			continue
		case "std.concurrent.Channel", "std.concurrent.ThreadPool", "std.concurrent.Semaphore":
			if name == "Channel" {
				name += "[T]"
			}
			calls[key] = fmt.Sprintf("%s(%s) -> %s", name, strings.Join(sig.labels(), ", "), name)
			continue
		}
		var typ Type
		var err error
		if strings.HasPrefix(owner, "std.") {
			typ, err = c.lookupModuleMemberType(owner, name, ast.Span{})
		} else {
			handle := &HandleType{Name: owner}
			if owner == "Future" || owner == "conc.Channel" || owner == "conc.Mutex" {
				handle.Elem = TypeVar{Name: "T"}
			}
			typ, err = c.lookupHandleMethod(handle, name, ast.Span{})
		}
		if err != nil {
			return nil, err
		}
		fn, ok := typ.(*FuncType)
		if !ok || fn.Return == nil {
			return nil, fmt.Errorf("no return type for %s", key)
		}
		calls[key] = fmt.Sprintf("%s(%s) -> %s", name, strings.Join(sig.labels(), ", "), fn.Return)
	}
	return calls, nil
}
