#!/bin/sh
# usage: runlast.sh order d ; prints last Clarabel iterate (objective = -pcost)
CTOL=1e-8 VERB=1 timeout 3000 python3 "$(dirname "$0")"/sw_sdp2.py $1 ${3:-seq} $2 2>&1 | awk -v o=$1 -v d=$2 '/^ *[0-9]+ +[-+]/{l=$0} /^WIT/{w=$0} END{split(l,a," "); print o, "d="d, "pcost="(-a[2]), "dcost="(-a[3]), "gap="a[4], "pres="a[5], (w?"OK":"ERR")}'
