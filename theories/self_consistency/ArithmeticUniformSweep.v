(** One actual greedy sweep decreases a positive cap in fixed observers.
    The only type-specific input is the provenance algebra of source
    occurrences. No output stamp, scope, or copy graph is supplied. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticRankedRedexProgram ArithmeticRankedRedexCases ArithmeticRankStampShiftFrame ArithmeticRankedOccurrenceInduction ArithmeticUniformStampObservers ArithmeticUniformRankedNodes ArithmeticUniformSweepWitness ArithmeticUniformSweepSite ArithmeticUniformSweepInduction ArithmeticUniformSweepLeaves ArithmeticUniformSweepBinary ArithmeticUniformSweepProvenance ArithmeticParallelPassObservation ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticSourceModelWitnesses.
Module ArithmeticUniformSweep.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticRankedRedexProgram.ArithmeticRankedRedexProgram ArithmeticRankedRedexCases.ArithmeticRankedRedexCases ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticUniformSweepSite.ArithmeticUniformSweepSite.
Local Abbreviation fs:=(nat->term).
Local Abbreviation rn:=rename_term.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation conf:=ArithmeticUniformSweepInduction.config.
Local Abbreviation fixed:=ArithmeticUniformSweepInduction.fixed.
Local Abbreviation pass:=ArithmeticUniformSweepInduction.pass.
Local Abbreviation pars:=ArithmeticUniformRankedNodes.pars.
Local Abbreviation rank:=ArithmeticUniformStampObservers.rank_size.
Local Abbreviation tracked:=ArithmeticUniformSweepWitness.tracked.
Local Abbreviation output:=ArithmeticUniformSweepWitness.output.
Local Abbreviation scope:=ArithmeticUniformSweepInduction.scope.
Local Abbreviation obs:=ArithmeticParallelPassObservation.obs.
Local Abbreviation action:=ArithmeticUniformSweepInduction.action.
Local Abbreviation motive:=ArithmeticUniformSweepInduction.motive.
Local Abbreviation mapped:=ArithmeticRankedOccurrenceInduction.mapped.
Local Abbreviation rules:=ArithmeticUniformSweepProvenance.rules.
Definition aligned (e:fs):Prop:=e 0=rank(fixed e) /\ e 1=fixed e 4 /\ e 2=fixed e 3 /\ e 3=Succ(fixed e 1).
Lemma align_ren e f (H:aligned e):aligned (ren f e).
Proof. destruct H as [a [b [c d]]];unfold aligned;unfold ren at 1 3 5 7;rewrite a,b,c,d,ArithmeticUniformStampObservers.rank_ren;repeat split;reflexivity. Qed.
Definition data_in G e k s (Z:aligned e) (D:data G k e s):data G k (pars (fixed e)) s.
Proof. destruct Z as [a [b [c d]]];destruct k as [[]|[]|[]];cbn [data] in D|-*.
 1-2:rewrite c,d in D;exact D.
 all:unfold left,right,entry in D|-*;rewrite a,b in D;exact D.
Defined.
Definition data_up G p k s K f (m:ext G K f) (C:data G k (pars p) s):data K k (pars (ren f p)) (ren f s).
Proof. destruct k as [[]|[]|[]];cbn [data] in C|-*.
 1-2:pose proof (m _ C) as H;rewrite ArithmeticCheckerFacts.fact_rename in H;cbn [map] in H;rewrite ArithmeticRankStampShiftFrame.source_rename in H;exact H.
 all:destruct C as [L R];split;match goal with |-left _ _ _ _=>pose proof (m _ L) as H|_=>pose proof (m _ R) as H end;unfold left,right,entry in H|-*;rewrite ArithmeticRankedRedexProgram.fact_rename in H;exact H.
Defined.
Definition mapped_up G A e k s K f (m:ext G K f) (I:mapped G (motive A) k e s):mapped K (motive A) k (ren f e) (ren f s).
Proof. destruct k as [v|v|v];[exact tt| |];destruct I as [L R];split.
 all:first [pose proof (m _ L) as H;rewrite ArithmeticRankedOccurrenceInduction.test_rename,ArithmeticUniformSweepBinary.first_ren in H;exact H|pose proof (m _ R) as H;rewrite ArithmeticRankedOccurrenceInduction.test_rename,ArithmeticUniformSweepBinary.second_ren,next_rename in H;exact H].
Defined.
Definition choose G A e k s u (laws:rules A) (S:site G A (fixed e) (pass e) (e 4) k s u) (I:mapped G (motive A) k e s):
 derives G (answer A (fixed e) (e 4) k s u).
Proof. destruct k as [v|v|v].
 - eapply (ArithmeticUniformSweepLeaves.advance G A (fixed e) (pass e) v s (e 4) u);[eapply and_left;exact (supplied0 S)|eapply and_left;eapply and_right;exact (supplied0 S)|exact (real S)|exact (parent S)| |exact (checked S)|apply and_intro;[exact (before S)|exact (ArithmeticUniformSweepProvenance.leaf A laws _ _ _ _ _ _ _ S)]].
   eapply right_equality;[apply symmetry;exact (cap S)|apply successor_right,reflexive].
 - destruct I as [L R];eapply (ArithmeticUniformSweepBinary.node_case G A e true v s u laws S);apply and_intro;assumption.
 - destruct I as [L R];eapply (ArithmeticUniformSweepBinary.node_case G A e false v s u laws S);apply and_intro;assumption.
Qed.
Theorem literal G A e (laws:rules A) (Z:aligned e) (U:derives G (supplied (fixed e) (pass e) (e 4))) (B:derives G (allowed A (fixed e) (pass e))):ArithmeticUniformSweepInduction.literal G A e.
Proof.
 intros k s C D IH;apply ArithmeticUniformSweepInduction.build;intros K f m u I.
 rewrite ArithmeticRankStampShiftFrame.source_rename,ArithmeticRankStampShiftFrame.stamp_rename,ArithmeticRankStampShiftFrame.grade_rename,ArithmeticRankStampShiftFrame.flag_rename in I|-*.
 eapply (choose K A (ren f e) k (ren f s) u laws);[constructor|exact (mapped_up _ _ _ _ _ _ _ m IH)].
 - pose proof (m _ U) as H;rewrite supplied_ren in H;exact H.
 - pose proof (m _ B) as H;rewrite allowed_ren in H;exact H.
 - exact (data_up G (fixed e) k s K f m (data_in G e k s Z D)).
 - destruct k as [[]|[]|[]];exact (m _ C).
 - eapply and_left;exact I.
 - eapply and_left;eapply and_left;eapply and_right;exact I.
 - eapply and_right;eapply and_left;eapply and_right;exact I.
 - eapply and_left;do 2 eapply and_right;exact I.
 - do 3 eapply and_right;exact I.
Qed.
Lemma fixed_slot p q d i:fixed (conf p q d) i=p i.
Proof. unfold fixed,conf;cbn;rewrite Nat.sub_0_r;reflexivity. Qed.
Lemma configured p q d:aligned (conf p q d).
Proof. unfold aligned;repeat rewrite fixed_slot;repeat split;reflexivity. Qed.
Theorem advance G A p q d n t l g h u (laws:rules A) (U:derives G (supplied p q d)) (B:derives G (allowed A p q)) (T:derives G (tracked A p (Succ d) n t l g h)) (N:derives G (scope p n t)) (O:derives G (obs q n t u)):
 derives G (output A p d n t l g h u).
Proof.
 pose (e:=conf p q d);rewrite <-(ArithmeticUniformSweepWitness.output_ext A (fixed e) p d n t l g h u (fixed_slot p q d)).
 eapply (ArithmeticUniformSweepInduction.run G A e (Succ d) n t l g h u).
 - eapply and_left;eapply and_right;eapply and_left;exact U.
 - intros K f m;eapply literal;[exact laws|apply align_ren,configured|pose proof (m _ U) as M;rewrite supplied_ren in M;exact M|].
   pose proof (m _ B) as M;rewrite allowed_ren in M;unfold allowed in M|-*;eapply eq_rect;[exact M|];apply ArithmeticRankedOccurrenceInduction.test_ext;intros [|[|[|[|[|[|[|[|i]]]]]]]];try reflexivity;unfold settings,ren,fixed,e,conf;cbn;rewrite Nat.sub_0_r;reflexivity.
 - eapply and_left;eapply and_left;exact T.
 - apply and_intro;[apply eq_reflexivity|apply and_intro;[rewrite (ArithmeticUniformSweepWitness.tracked_ext A (fixed e) p _ _ _ _ _ _ (fixed_slot p q d));exact T|apply and_intro;[exact N|exact O]]].
Qed.
End ArithmeticUniformSweep.
Print Assumptions ArithmeticUniformSweep.advance.
