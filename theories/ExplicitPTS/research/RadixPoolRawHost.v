From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortFusion RAMPortInjection PRAMPortSignature NetNativeRules NetPortNative.
From PTSrk.ExplicitPTS.research Require RadixPoolMerge RadixPoolBank RadixPoolHost RadixRAMStatements RadixPositionPorts RadixPoolQuery RadixPoolSteps RadixPoolFlow RadixRAMChild RadixRAMBuild RadixRAMTrie RadixBackendWire.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Definition pl s:=RadixPoolHost.K(RadixPositionPorts.Mem s).
Definition ph s:=match s with RadixPoolHost.K(RadixPositionPorts.Mem x)=>Some x|_=>None end.
Definition raw s:=RadixRAMStatements.child_l(RadixRAMChild.Old(RadixRAMBuild.Old s)).
Definition rh s:=match s with RadixRAMStatements.Old(RadixRAMScopeRun.Old(RadixRAMEvents.Old(RadixRAMProof.Old(RadixRAMBindings.Old(RadixRAMCast.Old(RadixRAMMark.Old(RadixRAMBranch.Old(RadixRAMContract.Old(RadixRAMSubstitute.Old(RadixRAMPrefix.Old(RadixRAMToken.Old(RadixRAMIndex.Old(RadixRAMCursor.Old(RadixRAMArithmetic.Old(RadixRAMPaths.Old(RadixRAMLiteral.Old(RadixRAMLocal.Old(RadixRAMChild.Old(RadixRAMBuild.Old(x))))))))))))))))))))=>Some x|_=>None end.
Lemma pl_inv s x:ph s=Some x->pl x=s. Proof. destruct s as[[p|p|p]|p|p];try discriminate;intros E;now injection E as <-. Qed.
Lemma raw_inv s x:rh s=Some x->raw x=s.
Proof. unfold rh;intro E;repeat match type of E with context[match ?y with _=>_ end]=>is_var y;destruct y;try discriminate end;injection E as <-;reflexivity. Qed.
Lemma pl_rules x y:RadixPoolHost.table(pl x)(pl y)=option_map(place pl)(RadixRAMTrie.table x y).
Proof. unfold pl;rewrite RadixPoolHost.front,RadixPositionPorts.mem_table;destruct(RadixRAMTrie.table x y);[cbn[option_map];now rewrite place_twice|reflexivity]. Qed.
Lemma raw_rules x y:RadixRAMStatements.table(raw x)(raw y)=option_map(place raw)(RadixRAMTrie.table x y).
Proof. unfold raw;rewrite RadixRAMStatements.child_rules,RadixRAMChild.inherited,RadixRAMBuild.inherited;destruct(RadixRAMTrie.table x y);[cbn[option_map];now rewrite !place_twice|reflexivity]. Qed.
Definition base:=RadixPoolMerge.label RadixPoolHost.label RadixRAMStatements.label.
Definition left:=@RadixPoolMerge.L RadixPoolHost.label RadixRAMStatements.label.
Definition right:=RadixPoolMerge.joinr pl rh.
Definition sign:=RadixPoolMerge.pos RadixPoolHost.pos RadixRAMStatements.pos.
Definition degree:=RadixPoolMerge.aux RadixPoolHost.aux RadixRAMStatements.aux.
Definition rules:=RadixPoolMerge.table pl raw ph rh RadixPoolHost.table RadixRAMStatements.table.
Lemma left_table x y:rules(left x)(left y)=option_map(place left)(RadixPoolHost.table x y). Proof. reflexivity. Qed.
Lemma right_table x y:rules(right x)(right y)=option_map(place right)(RadixRAMStatements.table x y).
Proof. apply(@RadixPoolMerge.right_table _ _ _ pl raw ph rh (fun _=>eq_refl) (fun _=>eq_refl) raw_inv RadixPoolHost.table RadixRAMStatements.table RadixRAMTrie.table pl_rules raw_rules). Qed.
Lemma right_sign s:sign(right s)=RadixRAMStatements.pos s. Proof. apply(@RadixPoolMerge.pol_r _ _ _ pl raw rh raw_inv RadixPoolHost.pos RadixRAMStatements.pos(fun _=>eq_refl)). Qed.
Lemma right_degree s:degree(right s)=RadixRAMStatements.aux s. Proof. apply(@RadixPoolMerge.aux_r _ _ _ pl raw rh raw_inv RadixPoolHost.aux RadixRAMStatements.aux(fun _=>eq_refl)). Qed.
Theorem signature:rules_well_formed sign degree rules 20.
Proof. apply(@RadixPoolMerge.bounded _ _ _ pl raw ph rh pl_inv (fun _=>eq_refl) raw_inv RadixPoolHost.pos RadixRAMStatements.pos RadixPoolHost.aux RadixRAMStatements.aux (fun _=>eq_refl)(fun _=>eq_refl)RadixPoolHost.table RadixRAMStatements.table 12 20 RadixPoolHost.signature RadixRAMStatements.signature). Qed.
Print Assumptions signature.
