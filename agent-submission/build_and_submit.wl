(* Build the essay notebook and submit it to the Rule 30 Prize as a partial result.
   Run in Mathematica or Wolfram Engine (version 14.3 or later) on a machine that has
   Lean 4.35.0 and the Rule 30 Prize kit at the verifier's commit, set up with setup.sh.
   Usage:  wolframscript -file build_and_submit.wl  /absolute/path/to/Rule30PrizeKit
   The script asks for your explicit consent before anything is sent. *)

kitDir = If[Length[$ScriptCommandLine] >= 2, Last[$ScriptCommandLine],
   InputString["Absolute path of the Rule30PrizeKit folder: "]];
If[! DirectoryQ[kitDir], Print["Kit folder not found: ", kitDir]; Exit[1]];
SetEnvironment["RULE30PRIZE_KIT" -> kitDir];
here = DirectoryName[$InputFileName];
SetDirectory[here];

(* 1. Signed in to the Wolfram Cloud as the human author *)
If[! TrueQ[$CloudConnected], CloudConnect[]];
If[! TrueQ[$CloudConnected], Print["Not connected to the Wolfram Cloud. Run CloudConnect[] and sign in."]; Exit[1]];
Print["Wolfram ID: ", $WolframID];

(* 2. LeanLink 1.2.x (1.3 and later cannot read the kit's Lean 4.35.0 build) *)
Scan[If[! StringStartsQ[#["Version"], "1.2."], PacletUninstall[#]] &, PacletFind["Wolfram/LeanLink"]];
If[PacletFind["Wolfram/LeanLink"] === {},
  PacletInstall["https://resources.wolframcloud.com/PacletRepository/pacletsitecontent/Paclets/Wolfram__LeanLink-1.2.8.paclet"]];
Needs["Wolfram`LeanLink`"];

(* 3. Build the notebook; this evaluates every cell *)
$CloudConnected;
md2nb = ResourceFunction["https://www.wolframcloud.com/obj/wolframinstitute/DeployedResources/Function/MarkdownToNotebook"];
nbFile = FileNameJoin[{here, "essay.nb"}];
md2nb[FileNameJoin[{here, "essay.md"}], nbFile, "UseCache" -> False, "EvaluateSeparator" -> None];
If[! FileExistsQ[nbFile], Print["The notebook was not built."]; Exit[1]];
Print["Lean source iconized: ", ! FreeQ[Import[nbFile, "NB"], "IconizedObject"]];
(* What the verifier will evaluate: the Lean source as the notebook's input cell holds it *)
srcFile = Import[FileNameJoin[{here, "Rule30Submission.lean"}], "Text", CharacterEncoding -> "UTF-8"];
inBoxes = FirstCase[Import[nbFile, "NB"], Cell[BoxData[b_], "Input", ___] /; ! FreeQ[b, "LeanImportString"] :> b, None, Infinity];
nbSrc = If[inBoxes === None, None,
   FirstCase[ToExpression[inBoxes, StandardForm, HoldComplete], HoldPattern[LeanImportString[x_, ___]] :> x, None, Infinity]];
If[! StringQ[nbSrc] || StringTrim[nbSrc] =!= StringTrim[srcFile],
  Print["The notebook does not carry the Lean source unchanged: nothing will be sent."];
  Print["Lines in the notebook's source: ", If[StringQ[nbSrc], StringCount[nbSrc, "\n"] + 1, nbSrc],
    "; in Rule30Submission.lean: ", StringCount[srcFile, "\n"]];
  Exit[1]];
Print["The notebook carries the Lean source unchanged (", StringCount[nbSrc, "\n"] + 1, " lines)."];

(* 4. Local check of the headline theorems *)
headlines = {"Rule30Submission.problem1_iff_exitBoundCore", "Rule30Submission.problem1_iff_exitBound",
   "Rule30Submission.phase_of_periodic", "Rule30Submission.exitBound_iff_core",
   "Rule30Submission.row_on_phase", "Rule30Submission.exit_white_of_trivial",
   "Rule30Submission.or_black_of_case_two", "Rule30Submission.not_one_and_two"};
env = LeanImportString[Import[FileNameJoin[{here, "Rule30Submission.lean"}], "Text", CharacterEncoding -> "UTF-8"], "ProjectDir" -> kitDir];
If[FailureQ[env], Print["LeanImportString failed: ", env]; Exit[1]];
Do[Print[h, "  kernel: ", env[h]["KernelCheck"], "  axioms: ", env[h]["Axioms"]], {h, headlines}];

(* 5. Submission, only after explicit consent *)
utf8 = FromCharacterCode[ToCharacterCode[#, "UTF-8"]] &;
repo = InputString["URL of your pull request to the kit (press Enter for #713): "];
If[! StringStartsQ[repo, "http"], repo = "https://github.com/WolframInstitute/Rule30PrizeKit/pull/713"];
params = <|
  "problem" -> "1", "claim" -> "partial",
  "title" -> "Problem 1 reduces to two cases of the exit bit on a refined white phase",
  "authors" -> "Tigran Nersissian; Claude; ChatGPT",
  "agent" -> "Claude (Anthropic), Claude Opus 5.5",
  "headlines" -> StringRiffle[headlines, ","],
  "repository" -> repo,
  "supersedes" -> "R30-20261217-4cd1bd",
  "abstract" -> Import[FileNameJoin[{here, "abstract.md"}], "Text", CharacterEncoding -> "UTF-8"]
  |>;
Print[Column[KeyValueMap[Row[{#1, ": ", #2}] &, params]]];
answer = InputString["\nSubmit this partial result to the Rule 30 Prize under your Wolfram ID " <>
   ToString[$WolframID] <> ", and agree to the Prize Guidelines? Type YES to submit: "];
If[answer =!= "YES", Print["Nothing was sent."]; Exit[0]];

res = URLExecute[
  CloudObject["https://www.wolframcloud.com/obj/rule-30-prize/Agents/api/submit"],
  Join[{"notebook" -> File[nbFile]},
   Normal[Map[utf8, params]], {"consent" -> "true"}],
  "RawJSON"];
Print[res];
