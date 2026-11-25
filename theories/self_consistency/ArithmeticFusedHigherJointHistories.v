(** At the last positive digit the ordinary image may still contain a redex.
    A single greedy observation of the penultimate body at the final normal
    argument is enough to determine every positive-length subject history. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticInductionSyntax ArithmeticCheckerFacts ArithmeticCheckerProgram ArithmeticFactTransport ArithmeticNormalHistorySyntax ArithmeticNormalHistoryTraversal
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticLambdaWorkerProfile ArithmeticProjectedRawInput ArithmeticParallelPassObservation
 ArithmeticGuardedSubstitutionSweep ArithmeticFusedZeroFrameWitnesses ArithmeticSourceModelWitnesses ArithmeticFusedHigherSweepSubstitution ArithmeticFusedOuterSourcePass
 ArithmeticGuardedJointHistorySyntax ArithmeticGuardedJointHistoryFrames ArithmeticGuardedJointHistorySupply ArithmeticGuardedJointHistories ArithmeticBoundedDigitSubstitution.
Module ArithmeticFusedHigherJointHistories.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticInductionSyntax.ArithmeticInductionSyntax
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticParallelPassObservation.ArithmeticParallelPassObservation
 ArithmeticGuardedJointHistorySyntax.ArithmeticGuardedJointHistorySyntax ArithmeticGuardedJointHistoryFrames.ArithmeticGuardedJointHistoryFrames
 ArithmeticGuardedJointHistorySupply.ArithmeticGuardedJointHistorySupply.
Local Abbreviation rn:=rename_term. Local Abbreviation one:=(Succ Zero).
Local Abbreviation raw:=ArithmeticGuardedSubstitutionSweep.raw. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation model:=ArithmeticCheckerFacts.model. Local Abbreviation mv:=ArithmeticFusedZeroFrameWitnesses.move.
Local Ltac field h:=first [exact h|exact (and_left _ _ _ h)|let x:=constr:(and_right _ _ _ h) in field x].
Definition arg_last G p a (rows:derives G (arg_history p))(bound:derives G (Le one (p 1)))(digit:derives G (arg_digit p one a)):
 derives G (actual (observer Argument p)(p 0)a(p 16)).
Proof.
 eapply (ArithmeticFusedOuterSourcePass.pass G (observer Argument p)(p 0)a(p 16)one);[apply eq_reflexivity|].
 eapply ArithmeticLambdaWorkerProfile.trim;[eapply transitive;[exact bound|eapply ArithmeticNormalHistorySyntax.length_bound;exact rows]|
 eapply ArithmeticNormalHistorySyntax.initial;exact rows|exact digit|eapply ArithmeticNormalHistoryTraversal.shorten;[exact bound|eapply ArithmeticNormalHistorySyntax.trace_rows;exact rows]].
Defined.
Definition last G N p q W R body v b a t u L {ordinary}(F:observed G N p ordinary)
 (qm:derives G (frame q))(mr:derives G (model W R (Succ W)))(db:derives G (body_digit p one body))(nv:derives G (nf N (p 0)(p 16)))
 (rv:derives G (raw W R body (p 16)v))(ov:derives G (obs q (p 0)v(p 10)))(d:derives G (data p one b a t u L)):derives G (Eq u (p 10)).
Proof.
 pose (picked:=ArithmeticNormalHistoryTraversal.digit_unique G _ _ one body b db (and_left _ _ _ (and_right _ _ _ d))).
 assert (second:derives G (raw W R b (p 16)v)).
 { eapply ArithmeticFactTransport.transport;[|exact rv];repeat first [split|apply eq_reflexivity|exact picked|exact tt]. }
 pose (e:=arg_last G p a (arg_rows _ _ _ F)(and_left _ _ _ d)(and_left _ _ _ (and_right _ _ _ (and_right _ _ _ d)))).
 eapply (ArithmeticFusedHigherSweepSubstitution.agree G N (observer Argument p)(observer Subject p)q (p 6)(p 7) W R (p 0)b a(p 16)t v u(p 10)).
 - exact (normal_model _ _ _ F).
 - exact (arg_frame _ _ _ F).
 - exact (subject_frame _ _ _ F).
 - exact qm.
 - exact (raw_model _ _ _ F).
 - exact mr.
 - exists (p 11),(p 12);split;[exact (scope_model _ _ _ F)|field d].
 - exists (p 11),(p 12);split;[exact (scope_model _ _ _ F)|field d].
 - exact e.
 - exact nv.
 - field d.
 - exact second.
 - apply or_right;eapply (ArithmeticFusedOuterSourcePass.history G (observer Subject p)(p 0)t u one L);[apply eq_reflexivity|field d].
 - exact ov.
Defined.
Local Ltac moved m h law:=let z:=fresh in pose proof (m _ h) as z;rewrite law in z;exact z.
Theorem at_one G N p q W R body v {ordinary}(F:observed G N p ordinary)
 (qm:derives G (frame q))(mr:derives G (model W R (Succ W)))(db:derives G (body_digit p one body))(nv:derives G (nf N (p 0)(p 16)))
 (rv:derives G (raw W R body (p 16)v))(ov:derives G (obs q (p 0)v(p 10))):derives G (level p one).
Proof.
 apply introduce;intros J f m b a t u L d.
 eapply (last J (rename_parameters f N)(ren f p)(ren f q)(rn f W)(rn f R)(rn f body)(rn f v)b a t u L (raise_observed _ _ _ _ _ m F)).
 - moved m qm frame_rename.
 - moved m mr ArithmeticCheckerFacts.model_rename.
 - unfold body_digit in db|-*;moved m db ArithmeticBoundedDigitSubstitution.bounded_digit_rename.
 - moved m nv ArithmeticHereditaryNormalSyntax.normal_rename.
 - moved m rv ArithmeticGuardedSubstitutionSweep.raw_ren.
 - moved m ov obs_rename.
 - exact d.
Qed.
Definition positive p:=level (ren S p)(Succ(Var 0)).
Lemma at_index p i:inst i (positive p)=level p (Succ i).
Proof. unfold inst,positive;rewrite level_sub;apply level_ext;intro j;apply instantiate_shift_term. Qed.
Lemma after_index p:subst_formula next_subst (positive p)=level (ren S p)(Succ(Succ(Var 0))).
Proof. unfold positive;rewrite level_sub;apply level_ext;intro j;apply ArithmeticOrderDeductions.next_shift. Qed.
Theorem positive_levels G N p {ordinary}(F:observed G N p ordinary)(s:service G p)(base:derives G (level p one)):derives G (All (positive p)).
Proof.
 apply induct;[apply level_bounded|rewrite at_index;exact base|].
 rewrite after_index;apply all_intro,imp_intro.
 match goal with |-derives (?b::_) _=>pose (m:=ArithmeticSourceModelWitnesses.under_binder G b) end.
 exact (ArithmeticGuardedJointHistories.next _ _ (ren S p)(Succ(Var 0))(raise_observed _ _ _ _ _ m F)(raised _ _ _ _ m s)(here _ _)).
Qed.
Theorem level_at G N p i k {ordinary}(F:observed G N p ordinary)(s:service G p)(base:derives G (level p one))(idx:derives G (Eq i (Succ k))):derives G (level p i).
Proof.
 pose proof (all_elim _ _ k (positive_levels G N p F s base)) as row;rewrite at_index in row.
 pose proof (eq_subst G (Succ k)i (predicate p)) as change;rewrite !pred_inst in change;exact (change (symmetry _ _ _ idx) row).
Qed.
End ArithmeticFusedHigherJointHistories.
Print Assumptions ArithmeticFusedHigherJointHistories.at_one.
Print Assumptions ArithmeticFusedHigherJointHistories.level_at.
