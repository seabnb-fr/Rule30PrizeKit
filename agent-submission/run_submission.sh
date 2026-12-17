#!/bin/bash
# Rule 30 Prize: set up the verifier's environment and submit the partial result
# "The row on a refined white phase of a periodic Rule 30 center".
# Run it in Terminal with:  bash <(curl -fsSL https://raw.githubusercontent.com/seabnb-fr/rule30prizekit/agent-submission/agent-submission/run_submission.sh)
set -euo pipefail
RAW=https://raw.githubusercontent.com/seabnb-fr/rule30prizekit/agent-submission/agent-submission
KIT="$HOME/Rule30PrizeKit"
WORK="$HOME/rule30-submission"

echo "== 1/5 Lean (elan)"
if ! command -v lake >/dev/null 2>&1; then
  [ -f "$HOME/.elan/env" ] || curl -fsSL https://elan.lean-lang.org/elan-init.sh | sh -s -- -y --default-toolchain leanprover/lean4:v4.35.0
  . "$HOME/.elan/env"
fi

echo "== 2/5 Rule 30 Prize kit at the verifier's commit"
commit=$(curl -fsSL https://www.wolframcloud.com/obj/rule-30-prize/Agents/api/environment | python3 -c 'import json,sys; print(json.load(sys.stdin)["kit"]["commit"])')
[ -d "$KIT/.git" ] || git clone https://github.com/WolframInstitute/Rule30PrizeKit "$KIT"
git -C "$KIT" fetch -q origin
git -C "$KIT" checkout -q "$commit"
echo "kit commit: $commit"

echo "== 3/5 kit setup (downloads prebuilt Mathlib, several GB; can take a while)"
sh "$KIT/setup.sh"

echo "== 4/5 submission files"
mkdir -p "$WORK"; cd "$WORK"
for f in essay.md abstract.md Rule30Submission.lean build_and_submit.wl; do curl -fsSLO "$RAW/$f"; done

echo "== 5/5 build the essay, check it, then ask for your consent before sending"
WS=$(command -v wolframscript || true)
for p in /usr/local/bin/wolframscript /Applications/WolframScript.app/Contents/MacOS/wolframscript /Applications/Wolfram.app/Contents/MacOS/wolframscript "/Applications/Wolfram Engine.app/Contents/MacOS/wolframscript"; do
  if [ -z "$WS" ] && [ -x "$p" ]; then WS="$p"; fi
done
[ -n "$WS" ] || { echo "wolframscript not found"; exit 1; }
export RULE30PRIZE_KIT="$KIT"
"$WS" -file build_and_submit.wl "$KIT"
