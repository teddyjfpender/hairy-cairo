#!/bin/bash
# queue.sh short|long COMMAND...: run a command when a place is free, in order of arrival.
# LOOP_SHORT and LOOP_LONG set the number of places. It waits while memory is short, and while
# the file "hold" exists next to it. Copy it into the state directory of the loop.
set -u
kind=$1; shift
here=$(cd "$(dirname "$0")" && pwd)
case "$kind" in short) places=${LOOP_SHORT:-5} ;; long) places=${LOOP_LONG:-3} ;; *) exit 64 ;; esac
queue="$here/queue-$kind"; mkdir -p "$queue"
ticket="$queue/$(python3 -I -c 'import time; print(time.time_ns())').$$"
: > "$ticket"
trap 'rm -f "$ticket"' EXIT
trap 'exit 143' TERM INT
free() { # percent of free memory
  if [ "$(uname)" = Darwin ]; then sysctl -n kern.memorystatus_level
  else awk '/MemTotal/ {t=$2} /MemAvailable/ {a=$2} END {print int(100*a/t)}' /proc/meminfo; fi
}
while :; do
  for f in "$queue"/*; do kill -0 "${f##*.}" 2>/dev/null || rm -f "$f"; done
  place=$(ls "$queue" | sort -n | grep -n "\\.$$\$" | cut -d: -f1)
  [ ! -e "$here/hold" ] && [ "$(free)" -ge 30 ] && [ -n "$place" ] && [ "$place" -le "$places" ] && break
  sleep 5
done
"$@"
