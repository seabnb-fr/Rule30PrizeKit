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
md2nb[FileNameJoin[{here, "essay.md"}], nbFile, "UseCache" -> False];
If[! FileExistsQ[nbFile], Print["The notebook was not built."]; Exit[1]];
Print["Lean source iconized: ", ! FreeQ[Import[nbFile, "NB"], "IconizedObject"]];
nbText = ReadString[nbFile];
If[StringContainsQ[nbText, "LeanImport::err"] || ! StringContainsQ[nbText, "LeanEnvironment"],
  Print["The notebook's rule30Submission is not a LeanEnvironment: nothing will be sent. Copy these lines to Claude:"];
  Print[StringTake[#, UpTo[1500]] & /@ StringCases[nbText, "LeanImport::err" ~~ Shortest[___] ~~ "\n\n", 1]];
  Exit[1]];
Print["rule30Submission in the notebook: LeanEnvironment"];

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
