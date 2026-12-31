From Stdlib Require Import Lists.List.
From PTSrk.ExplicitPTS.research Require RadixPorts RadixRankPorts RadixAdjacentPorts RadixReplyMachine RadixReplyPorts RadixScatterPairPorts RadixScatterNext RadixGatherSeedPorts RadixGatherDirectoryPorts RadixDriveRules RadixVerdictPorts RadixLoadRules RadixLevelHost.
Import ListNotations.
Set Implicit Arguments.
Definition covers {A}(xs:list A):=forall x,In x xs.
Definition booleans:=[false;true].
Definition options:=[@None bool;Some false;Some true].
Lemma every_boolean:covers booleans. Proof. intros [];cbn;auto. Qed.
Lemma every_option:covers options. Proof. intros [[]|];cbn;auto. Qed.
Create HintDb inventory.
#[local] Hint Resolve every_boolean every_option : inventory.

Definition two {A B C}(f:A->B->C) xs ys:=flat_map(fun a=>map(f a)ys)xs.
Definition three {A B C D}(f:A->B->C->D) xs ys zs:=flat_map(fun a=>two(f a)ys zs)xs.
Lemma pair_in {A B C} (f:A->B->C) xs ys a b:covers xs->covers ys->In(f a b)(two f xs ys).
Proof. intros X Y;apply in_flat_map;exists a;split;[apply X|apply in_map,Y]. Qed.
Lemma triple_in {A B C D} (f:A->B->C->D) xs ys zs a b c:covers xs->covers ys->covers zs->In(f a b c)(three f xs ys zs).
Proof. intros X Y Z;apply in_flat_map;exists a;split;[apply X|apply pair_in;assumption]. Qed.
Ltac component := first [solve [left;reflexivity]|solve [apply in_map;auto with inventory]|
 solve [apply pair_in;auto with inventory]|solve [apply triple_in;auto with inventory]].
Ltac select_component := first [component|apply in_or_app;first [left;component|right;select_component]].

Definition sorts:list RadixPorts.symbol:=
[RadixPorts.EmptyTree] ++ [RadixPorts.Single] ++ [RadixPorts.Branch] ++
 [RadixPorts.EndKey] ++ (map RadixPorts.Digit booleans) ++ (two RadixPorts.PairOut booleans booleans) ++
 [RadixPorts.Split] ++ [RadixPorts.Pop] ++ [RadixPorts.JoinLeft] ++
 (two RadixPorts.JoinRight booleans booleans) ++ [RadixPorts.Continue] ++ [RadixPorts.Iterate].
Lemma all_sorts:covers sorts.
Proof. intros [];unfold sorts;select_component. Qed.
#[local] Hint Resolve all_sorts : inventory.
Definition modes:list RadixRankPorts.mode:=
[RadixRankPorts.Sum] ++ (map RadixRankPorts.Prefix booleans).
Lemma all_modes:covers modes.
Proof. intros [];unfold modes;select_component. Qed.
#[local] Hint Resolve all_modes : inventory.
Definition frames:list RadixRankPorts.frame:=
(two RadixRankPorts.SumJoin booleans booleans) ++ (three RadixRankPorts.PrefixJoin booleans booleans booleans).
Lemma all_frames:covers frames.
Proof. intros [];unfold frames;select_component. Qed.
#[local] Hint Resolve all_frames : inventory.
Definition ranks:list RadixRankPorts.symbol:=
(map RadixRankPorts.Lane booleans) ++ (three RadixRankPorts.Branch booleans booleans booleans) ++ (map RadixRankPorts.Value booleans) ++
 (map RadixRankPorts.Run modes) ++ (map RadixRankPorts.First frames) ++ (two RadixRankPorts.Second frames booleans) ++
 [RadixRankPorts.End] ++ (map RadixRankPorts.Bit booleans) ++ [RadixRankPorts.Loop] ++
 [RadixRankPorts.StartDown] ++ [RadixRankPorts.Resume].
Lemma all_ranks:covers ranks.
Proof. intros [];unfold ranks;select_component. Qed.
#[local] Hint Resolve all_ranks : inventory.
Definition adjacent:list RadixAdjacentPorts.symbol:=
(map RadixAdjacentPorts.R ranks) ++ (two RadixAdjacentPorts.Seen booleans booleans) ++ (map RadixAdjacentPorts.Saved booleans) ++
 (map RadixAdjacentPorts.Value booleans) ++ [RadixAdjacentPorts.Raise] ++ (map RadixAdjacentPorts.Take booleans) ++
 (map RadixAdjacentPorts.Lower options) ++ (map RadixAdjacentPorts.First booleans) ++ (two RadixAdjacentPorts.Second booleans booleans) ++
 [RadixAdjacentPorts.Iterate] ++ [RadixAdjacentPorts.StartDown] ++ [RadixAdjacentPorts.Resume] ++
 (map RadixAdjacentPorts.SortOp sorts) ++ [RadixAdjacentPorts.StartKeys] ++ [RadixAdjacentPorts.StartRank].
Lemma all_adjacent:covers adjacent.
Proof. intros [];unfold adjacent;select_component. Qed.
#[local] Hint Resolve all_adjacent : inventory.
Definition fields:list RadixReplyMachine.field:=
[RadixReplyMachine.Address] ++ [RadixReplyMachine.Datum].
Lemma all_fields:covers fields.
Proof. intros [];unfold fields;select_component. Qed.
#[local] Hint Resolve all_fields : inventory.
Definition directions:list RadixReplyMachine.direction:=
(map RadixReplyMachine.Up fields) ++ (two RadixReplyMachine.Down fields options).
Lemma all_directions:covers directions.
Proof. intros [];unfold directions;select_component. Qed.
#[local] Hint Resolve all_directions : inventory.
Definition replies:list RadixReplyPorts.control:=
(three RadixReplyPorts.Store booleans booleans booleans) ++ (map RadixReplyPorts.BranchCell options) ++ (map RadixReplyPorts.Live options) ++
 [RadixReplyPorts.Open] ++ [RadixReplyPorts.SkipKey] ++ [RadixReplyPorts.ReadTag] ++
 (map RadixReplyPorts.Walk directions) ++ (two RadixReplyPorts.Pop booleans booleans) ++ [RadixReplyPorts.First] ++
 (map RadixReplyPorts.Second options) ++ (map RadixReplyPorts.Op fields) ++ [RadixReplyPorts.End] ++
 [RadixReplyPorts.Next] ++ [RadixReplyPorts.Loop] ++ (map RadixReplyPorts.NextDown fields) ++
 [RadixReplyPorts.Clean] ++ [RadixReplyPorts.DropInput] ++ [RadixReplyPorts.DropAcc] ++
 (map RadixReplyPorts.Collected booleans) ++ [RadixReplyPorts.PFirst] ++ (map RadixReplyPorts.PSecond booleans) ++
 [RadixReplyPorts.ToSort].
Lemma all_replies:covers replies.
Proof. intros [];unfold replies;select_component. Qed.
#[local] Hint Resolve all_replies : inventory.
Definition pairs:list RadixScatterPairPorts.cmd:=
[RadixScatterPairPorts.DirCell] ++ [RadixScatterPairPorts.DirFork] ++ [RadixScatterPairPorts.Done] ++
 [RadixScatterPairPorts.Begin] ++ [RadixScatterPairPorts.Select] ++ [RadixScatterPairPorts.First] ++
 [RadixScatterPairPorts.Second] ++ [RadixScatterPairPorts.ToRank] ++ (map RadixScatterPairPorts.ReadWord booleans) ++
 (map RadixScatterPairPorts.ReadEnd booleans) ++ (map RadixScatterPairPorts.ReadFlag booleans) ++ (map RadixScatterPairPorts.Flip booleans) ++
 (map RadixScatterPairPorts.Copy booleans).
Lemma all_pairs:covers pairs.
Proof. intros [];unfold pairs;select_component. Qed.
#[local] Hint Resolve all_pairs : inventory.
Definition nexts:list RadixScatterNext.cmd:=
[RadixScatterNext.QLeaf] ++ [RadixScatterNext.QFork] ++ (map RadixScatterNext.Out booleans) ++
 [RadixScatterNext.Build] ++ [RadixScatterNext.Collect] ++ [RadixScatterNext.Query] ++
 [RadixScatterNext.First] ++ (map RadixScatterNext.Second booleans) ++ [RadixScatterNext.Release] ++
 [RadixScatterNext.ReleaseSaved] ++ [RadixScatterNext.RCopy] ++ [RadixScatterNext.RBack] ++
 (map RadixScatterNext.Flip booleans) ++ (map RadixScatterNext.Put booleans).
Lemma all_nexts:covers nexts.
Proof. intros [];unfold nexts;select_component. Qed.
#[local] Hint Resolve all_nexts : inventory.
Definition seeds:list RadixGatherSeedPorts.cmd:=
[RadixGatherSeedPorts.Boot] ++ [RadixGatherSeedPorts.Flag] ++ [RadixGatherSeedPorts.ToNumber] ++
 [RadixGatherSeedPorts.Swap] ++ [RadixGatherSeedPorts.Out] ++ [RadixGatherSeedPorts.Count] ++
 [RadixGatherSeedPorts.Reverse] ++ [RadixGatherSeedPorts.Address] ++ [RadixGatherSeedPorts.Token] ++
 [RadixGatherSeedPorts.First] ++ [RadixGatherSeedPorts.Second] ++ [RadixGatherSeedPorts.Done].
Lemma all_seeds:covers seeds.
Proof. intros [];unfold seeds;select_component. Qed.
#[local] Hint Resolve all_seeds : inventory.
Definition directories:list RadixGatherDirectoryPorts.cmd:=
[RadixGatherDirectoryPorts.Mark] ++ [RadixGatherDirectoryPorts.MFirst] ++ [RadixGatherDirectoryPorts.MSecond] ++
 [RadixGatherDirectoryPorts.Marked] ++ [RadixGatherDirectoryPorts.Number] ++ [RadixGatherDirectoryPorts.Zip] ++
 [RadixGatherDirectoryPorts.ForkAt] ++ [RadixGatherDirectoryPorts.LeafAt] ++ [RadixGatherDirectoryPorts.Seal] ++
 [RadixGatherDirectoryPorts.Index] ++ [RadixGatherDirectoryPorts.Parent] ++ (map RadixGatherDirectoryPorts.LeftBit booleans) ++
 [RadixGatherDirectoryPorts.RestoreP] ++ [RadixGatherDirectoryPorts.RestoreL] ++ [RadixGatherDirectoryPorts.DFirst] ++
 [RadixGatherDirectoryPorts.DSecond] ++ [RadixGatherDirectoryPorts.Dirs] ++ [RadixGatherDirectoryPorts.Finish] ++
 [RadixGatherDirectoryPorts.Template] ++ [RadixGatherDirectoryPorts.Stitch].
Lemma all_directories:covers directories.
Proof. intros [];unfold directories;select_component. Qed.
#[local] Hint Resolve all_directories : inventory.
Definition drives:list RadixDriveRules.control:=
[RadixDriveRules.Stop] ++ [RadixDriveRules.More] ++ [RadixDriveRules.Fields] ++
 [RadixDriveRules.Head] ++ [RadixDriveRules.Empty] ++ [RadixDriveRules.Keep] ++
 [RadixDriveRules.Complete] ++ [RadixDriveRules.Loop] ++ [RadixDriveRules.Select] ++
 [RadixDriveRules.Save] ++ [RadixDriveRules.Feed] ++ [RadixDriveRules.Connect].
Lemma all_drives:covers drives.
Proof. intros [];unfold drives;select_component. Qed.
#[local] Hint Resolve all_drives : inventory.
Definition verdicts:list RadixVerdictPorts.cmd:=
[RadixVerdictPorts.Connect] ++ [RadixVerdictPorts.Begin] ++ [RadixVerdictPorts.See] ++
 [RadixVerdictPorts.DropL] ++ [RadixVerdictPorts.PeekR] ++ [RadixVerdictPorts.DropR] ++
 [RadixVerdictPorts.ReadL] ++ [RadixVerdictPorts.ReadR] ++ (map RadixVerdictPorts.Test booleans) ++
 (two RadixVerdictPorts.Take booleans booleans) ++ (map RadixVerdictPorts.Final booleans) ++ [RadixVerdictPorts.First] ++
 (map RadixVerdictPorts.Second booleans) ++ (map RadixVerdictPorts.Answer booleans) ++ [RadixVerdictPorts.Erase] ++
 [RadixVerdictPorts.Park] ++ (map RadixVerdictPorts.Return booleans).
Lemma all_verdicts:covers verdicts.
Proof. intros [];unfold verdicts;select_component. Qed.
#[local] Hint Resolve all_verdicts : inventory.
Definition loads:list RadixLoadRules.cmd:=
[RadixLoadRules.Cell] ++ [RadixLoadRules.End] ++ [RadixLoadRules.Boot] ++
 [RadixLoadRules.Read] ++ [RadixLoadRules.Get] ++ [RadixLoadRules.Use] ++
 [RadixLoadRules.Check] ++ [RadixLoadRules.Drain] ++ [RadixLoadRules.After] ++
 [RadixLoadRules.FinishBank].
Lemma all_loads:covers loads.
Proof. intros [];unfold loads;select_component. Qed.
#[local] Hint Resolve all_loads : inventory.
Definition labels:list RadixLevelHost.symbol:=
(map RadixLevelHost.Adj adjacent) ++ (map RadixLevelHost.Lookup replies) ++ (map RadixLevelHost.Pair pairs) ++
 (map RadixLevelHost.Next nexts) ++ (map RadixLevelHost.Init seeds) ++ (map RadixLevelHost.Drive drives) ++
 (map RadixLevelHost.BuildDir directories) ++ (map RadixLevelHost.Verdict verdicts) ++ (map RadixLevelHost.Load loads).
Lemma all_labels:covers labels.
Proof. intros [];unfold labels;select_component. Qed.
#[local] Hint Resolve all_labels : inventory.
Print Assumptions all_labels.
