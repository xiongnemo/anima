#!/usr/bin/env bash
set -euo pipefail

# Only the signed Ubuntu archives supply these packages. Ignore unrelated
# third-party feeds preinstalled on the runner, without changing its config.
sources=/etc/apt/sources.list.d/ubuntu.sources
if [[ ! -f "$sources" ]]; then
    sources=/etc/apt/sources.list
fi
apt=(sudo apt-get -o "Dir::Etc::sourcelist=$sources" -o Dir::Etc::sourceparts=-)
"${apt[@]}" update
"${apt[@]}" install -y build-essential libssl-dev libgc-dev "$@"
