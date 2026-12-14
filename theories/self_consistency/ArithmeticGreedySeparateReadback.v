(** Scope, the reduction ledger and endpoint normality can be certified in
    three independent original tables. Only their numeric bounds enter the
    common standardization observer. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticDomainSyntax ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedFacts ArithmeticNormalizedProgram ArithmeticOriginalStepProgram
 ArithmeticNormalHistorySyntax ArithmeticGreedyStandardReadback ArithmeticGreedyStandardCount ArithmeticGreedyStandardAdvance
 ArithmeticGreedyStandardHistoryStep ArithmeticGreedyStandardHistorySyntax ArithmeticGreedyStandardHistory ArithmeticGreedySweepReadback ArithmeticStandardIdentity ArithmeticStandardBounds
 ArithmeticStandardChainSyntax ArithmeticCommonStandardChain ArithmeticConstructedStandardReadback ArithmeticConstructedStandardReadbackSyntax
 ArithmeticRelativeModelCarrier ArithmeticModelCarrier ArithmeticFusedZeroFrameWitnesses ArithmeticSuperdevelopmentSubstitutionInduction
 ArithmeticStandardBoundedPrefix ArithmeticSuccessorDeductions ArithmeticDigitBounds ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticFiniteSetActions.
Module ArithmeticGreedySeparateReadback.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation mv:=ArithmeticFusedZeroFrameWitnesses.move.
Local Abbreviation out:=ArithmeticConstructedStandardReadbackSyntax.package.
Local Abbreviation orig:=ArithmeticOriginalStepProgram.model.
Local Abbreviation norm:=ArithmeticNormalizedFacts.fact.
Local Abbreviation normal_model:=ArithmeticNormalizedFacts.model.
Local Abbreviation hist:=ArithmeticNormalHistorySyntax.history.
Local Abbreviation chain:=ArithmeticStandardChainSyntax.common.
Local Abbreviation ready:=ArithmeticGreedyStandardHistoryStep.settings.

Local Ltac sum_part:=first [apply reflexive|apply ArithmeticAdditionCancellation.extend_right|eapply transitive;[|apply ArithmeticDigitBounds.extend_left];sum_part].
Local Ltac carried m H law:=let e:=fresh in pose proof (m _ H) as e;rewrite law in e;exact e.
Definition start G p I U (F:ready G p) (MI:derives G (model I U (Succ I))) (SC:derives G (fact U (Succ I) Scope [p 13;p 14]))
 (Room:derives G (Le (ArithmeticStandardBounds.limit I) (p 0))):
 derives G (ArithmeticGreedyStandardHistorySyntax.reach p (p 14) Zero).
Proof.
 pose proof (ArithmeticGreedyStandardAdvance.models (ArithmeticGreedyStandardHistoryStep.core F)) as M.
 apply and_intro;[exact (ArithmeticGreedyStandardAdvance.scoped (ArithmeticGreedyStandardHistoryStep.core F))|eapply ArithmeticStandardBoundedPrefix.introduce;[apply zero|]].
 exact (ArithmeticStandardIdentity.identity G I U (p 0) (p 2) (Succ(p 0)) (p 3) (p 0) (p 4) (p 13) (p 14) MI
 (ArithmeticStandardChainSyntax.head _ _ _ _ _ _ _ _ _ M) (ArithmeticStandardChainSyntax.standard _ _ _ _ _ _ _ _ _ M) Room Room SC).
Defined.
Definition finish G p (F:ready G p) (Seed:derives G (ArithmeticGreedyStandardHistorySyntax.reach p (p 14) Zero))
 (Normal:derives G (norm (p 2) (Succ(p 0)) ArithmeticNormalizedProgram.Normal [p 13;p 15])):derives G (out (p 0) (p 13) (p 14) (p 15)).
Proof.
 pose proof (and_right _ _ _ (ArithmeticGreedyStandardHistory.standard G p F Seed)) as H;unfold ArithmeticStandardBoundedPrefix.result in H;eapply ex_elim;[exact H|].
 unfold shift_formula;rewrite ArithmeticConstructedStandardReadbackSyntax.package_rename.
 match goal with |-derives (?A::?C) _=>assert (m:mv G (A::C) S) by (intros X h;apply under,renaming;exact h) end.
 pose (q:=ren S p);pose proof (ArithmeticGreedyStandardHistoryStep.lift _ _ _ _ m F) as ff.
 eapply (ArithmeticConstructedStandardReadback.from_point _ (q 0) (q 1) (q 2) (q 3) (q 4) (q 13) (q 14) (Var 0) (q 15));apply and_intro;
 [exact (ArithmeticGreedyStandardAdvance.models (ArithmeticGreedyStandardHistoryStep.core ff))|apply and_intro;[eapply and_right;apply here|carried m Normal ArithmeticNormalizedFacts.fact_rename]].
Qed.
Definition budget W V I J N n t l:=Add (ArithmeticGreedyStandardReadback.carrier W V N n t l) (Add I (Add (ArithmeticStandardBounds.limit I) J)).
Lemma budget_rename W V I J N n t l f:rename_term f (budget W V I J N n t l)=budget (rename_term f W) (rename_term f V)
 (rename_term f I) (rename_term f J) (rename_term f N) (rename_term f n) (rename_term f t) (rename_term f l).
Proof. unfold budget;cbn [rename_term];rewrite ArithmeticGreedyStandardReadback.carrier_rename,ArithmeticStandardBounds.limit_rename;reflexivity. Qed.
Definition monotone G W V I J N n t l j (H:derives G (Le l j)):derives G (Le (budget W V I J N n t l) (budget W V I J N n t j)).
Proof. apply ArithmeticAdditionOrder.left_monotone,ArithmeticGreedySweepReadback.read_bound;exact H. Defined.
Definition tables G W V I J N R Q U T C n t u l L B A F H S X
 (Width:derives G (Le (budget W V I J N n t l) B)) (MR:derives G (model W R (Succ W))) (MQ:derives G (orig V R (Succ W) Q))
 (MI:derives G (model I U (Succ I))) (MJ:derives G (model J T (Succ J))) (MN:derives G (normal_model N T (Succ J) C (Succ N)))
 (SC:derives G (fact U (Succ I) Scope [n;t])) (Trace:derives G (hist V Q n t u l L))
 (NF:derives G (norm C (Succ N) ArithmeticNormalizedProgram.Normal [n;u]))
 (M:derives G (chain B A F H S)) (Big:derives G (orig B A (Succ B) X)):derives G (out B n t u).
Proof.
 pose (p:=ArithmeticGreedyStandardReadback.slots W V N R Q C Zero n t u l L B A F H S X).
 assert (width:derives G (Le (ArithmeticGreedyStandardReadback.carrier W V N n t l) B)) by (eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|exact Width]).
 assert (i:derives G (Le I B)) by (eapply transitive;[|exact Width];unfold budget;sum_part).
 assert (j:derives G (Le J B)) by (eapply transitive;[|exact Width];unfold budget;sum_part).
 assert (n0:derives G (Le N B)) by (eapply transitive;[|exact width];unfold ArithmeticGreedyStandardReadback.carrier;sum_part).
 pose proof (ArithmeticStandardChainSyntax.original _ _ _ _ _ _ _ _ _ M) as mm.
 pose proof (ArithmeticModelCarrier.original_fact G I B U A Scope [n;t] i MI mm SC) as scope0.
 assert (D:ready G p).
 {constructor;[constructor;[exact M|exact scope0|unfold p,ArithmeticGreedyStandardReadback.slots,ArithmeticGreedyStandardReadback.data;sum_part|
 unfold p,ArithmeticGreedyStandardReadback.slots,ArithmeticGreedyStandardReadback.data;sum_part|eapply transitive;[|exact width];unfold ArithmeticGreedyStandardReadback.carrier,p,ArithmeticGreedyStandardReadback.slots;sum_part]|
 exact MR|exact MQ|exact Big|eapply transitive;[|exact width];unfold ArithmeticGreedyStandardReadback.carrier;sum_part|
 eapply transitive;[|exact width];unfold ArithmeticGreedyStandardReadback.carrier;sum_part|unfold p,ArithmeticGreedyStandardReadback.slots,ArithmeticGreedyStandardReadback.data;sum_part|exact Trace]. }
 eapply (finish _ p D);[eapply (start _ p I U D MI SC);eapply transitive;[|exact Width];unfold budget;sum_part|].
 eapply (ArithmeticRelativeModelCarrier.normalized_fact G N B T (Succ J) A (Succ B) C F ArithmeticNormalizedProgram.Normal [n;u]);
 [exact n0|apply ArithmeticSuccessorDeductions.successor_monotone;exact j|exact (ArithmeticModelCarrier.original_included _ _ _ _ _ j MJ mm)|exact MN|
 exact (ArithmeticStandardChainSyntax.normal _ _ _ _ _ _ _ _ _ M)|exact NF].
Defined.
Definition observers G B Z
 (go:forall K f,mv G K f->forall A F H S X,derives K (chain (rename_term f B) A F H S)->
 derives K (orig (rename_term f B) A (Succ (rename_term f B)) X)->derives K (rename_formula f Z)):derives G Z.
Proof.
 pose proof (ArithmeticCommonStandardChain.construct G B) as M;unfold ArithmeticCommonStandardChain.package in M.
 eapply (eliminate 4 _);[|exact M];unfold raise.
 match goal with |-derives (?F::?C) _=>pose (K:=F::C);pose proof (ArithmeticFusedZeroFrameWitnesses.raised 4 (ArithmeticFiniteSetActions.capacity (Succ B)) G F) as m end.
 set (f:=fun i=>4+i);eapply ex_elim;[exact (ArithmeticOriginalStepProgram.exists_model K (up 4 B) (Var 3) (Succ (up 4 B)))|].
 match goal with |-derives (?F::?C) _=>assert (h:mv K (F::C) S) by (intros X H;apply under,renaming;exact H) end.
 assert (C:derives K (chain (up 4 B) (Var 3) (Var 2) (Var 1) (Var 0))) by apply here.
 unfold shift_formula;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 assert (e:shift_term (up 4 B)=rename_term (fun i=>S (4+i)) B) by (unfold shift_term,up;apply rename_term_comp).
 eapply (go _ (fun i=>S (4+i)) _ (Var 4) (Var 3) (Var 2) (Var 1) (Var 0));rewrite <-e;[|eapply and_right;apply here].
 pose proof (h _ C) as c;rewrite ArithmeticStandardChainSyntax.common_rename in c;exact c.
 Unshelve. intros A d;pose proof (h _ (m _ d)) as b;unfold f,up in b;rewrite ArithmeticDomainSyntax.rename_formula_comp in b;exact b.
Defined.
Theorem read_at G W V I J N R Q U T C n t u l L B
 (Width:derives G (Le (budget W V I J N n t l) B)) (MR:derives G (model W R (Succ W))) (MQ:derives G (orig V R (Succ W) Q))
 (MI:derives G (model I U (Succ I))) (MJ:derives G (model J T (Succ J))) (MN:derives G (normal_model N T (Succ J) C (Succ N)))
 (SC:derives G (fact U (Succ I) Scope [n;t])) (Trace:derives G (hist V Q n t u l L))
 (NF:derives G (norm C (Succ N) ArithmeticNormalizedProgram.Normal [n;u])):derives G (out B n t u).
Proof.
 apply (observers G B);intros K f m A F H S X Ch Big;rewrite ArithmeticConstructedStandardReadbackSyntax.package_rename.
 eapply (tables K (rename_term f W) (rename_term f V) (rename_term f I) (rename_term f J) (rename_term f N)
 (rename_term f R) (rename_term f Q) (rename_term f U) (rename_term f T) (rename_term f C) _ _ _
 (rename_term f l) (rename_term f L) _ A F H S X).
 - pose proof (m _ Width) as w;cbn [rename_formula] in w;rewrite budget_rename in w;exact w.
 - carried m MR model_rename. - carried m MQ ArithmeticOriginalStepProgram.model_rename. - carried m MI model_rename.
 - carried m MJ model_rename. - carried m MN ArithmeticNormalizedFacts.model_rename. - carried m SC fact_rename.
 - carried m Trace ArithmeticNormalHistorySyntax.history_rename. - carried m NF ArithmeticNormalizedFacts.fact_rename.
 - exact Ch. - exact Big.
Qed.
End ArithmeticGreedySeparateReadback.
Print Assumptions ArithmeticGreedySeparateReadback.read_at.
