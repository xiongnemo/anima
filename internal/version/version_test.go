package version

import "testing"

func TestBuildString(t *testing.T) {
	tests := []struct {
		name      string
		build     Build
		want      string
		wantBase  string
		isRelease bool
	}{
		{
			name: "exact clean release tag",
			build: Build{
				Tag:             "v0.2.0",
				CommitsSinceTag: 0,
				Branch:          "release",
				Commit:          "abcdef0123456789",
				Dirty:           false,
			},
			want:      "v0.2.0",
			wantBase:  "v0.2.0",
			isRelease: true,
		},
		{
			name: "dirty exact tag is not release",
			build: Build{
				Tag:             "v0.2.0",
				CommitsSinceTag: 0,
				Branch:          "main",
				Commit:          "abcdef0123456789",
				Dirty:           true,
			},
			want:      "v0.2.0-main-abcdef012345-dirty",
			wantBase:  "v0.2.0",
			isRelease: false,
		},
		{
			name: "commits ahead of exact tag advance patch",
			build: Build{
				Tag:             "v0.2.0",
				CommitsSinceTag: 5,
				Branch:          "main",
				Commit:          "0123456789abcdef0000",
				Dirty:           false,
			},
			want:      "v0.2.5-main-0123456789ab",
			wantBase:  "v0.2.5",
			isRelease: false,
		},
		{
			name: "fallback base without any tag",
			build: Build{
				Tag:             "",
				CommitsSinceTag: 84,
				Branch:          "main",
				Commit:          "67e586b123459999",
				Dirty:           false,
			},
			want:      "v0.0.85-main-67e586b12345",
			wantBase:  "v0.0.85",
			isRelease: false,
		},
		{
			name: "prerelease tag ignored as base",
			build: Build{
				Tag:             "v0.0.85-main-67e586b12345",
				CommitsSinceTag: 10,
				Branch:          "feat/foo bar",
				Commit:          "deadbeef",
				Dirty:           false,
			},
			want:      "v0.0.11-feat-foo-bar-deadbeef",
			wantBase:  "v0.0.11",
			isRelease: false,
		},
	}

	for _, tc := range tests {
		t.Run(tc.name, func(t *testing.T) {
			if got := tc.build.String(); got != tc.want {
				t.Errorf("String() = %q, want %q", got, tc.want)
			}
			if got := tc.build.BaseVersion(); got != tc.wantBase {
				t.Errorf("BaseVersion() = %q, want %q", got, tc.wantBase)
			}
			if got := tc.build.IsRelease(); got != tc.isRelease {
				t.Errorf("IsRelease() = %v, want %v", got, tc.isRelease)
			}
		})
	}
}
