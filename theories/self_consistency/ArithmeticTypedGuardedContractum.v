(** Original typing, normal forms and the literal beta substitution yield
    a bounded rank stamp whose surviving binders all retain their grades. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticScopeCarrier ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticSelectedStampWitness ArithmeticSelectedStampStorage ArithmeticSelectedStampLeaves ArithmeticSelectedStampJoins ArithmeticSelectedStampSupply ArithmeticSelectedStampSynthesis ArithmeticSelectedDeclarationHead ArithmeticSelectedStampPrefixSupply ArithmeticTypingShiftSetup ArithmeticTypingOffsetParameters ArithmeticRankStampNodes ArithmeticRankStampWitness ArithmeticTypedContractumStamps ArithmeticTypedContractumScope ArithmeticGuardedContractumStore ArithmeticStampCopyGuardedAllocation ArithmeticStampCopyGuardedSupply ArithmeticStampCopyGuardedSource ArithmeticTypedGuardedContractumBudget ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticTypedGuardedContractum.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax.ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax ArithmeticSelectedStampWitness.ArithmeticSelectedStampWitness ArithmeticTypedContractumStamps.ArithmeticTypedContractumStamps.
Local Abbreviation fs:=(nat->term).
Local Abbreviation rn:=rename_term.
Local Abbreviation ext:=(ArithmeticCheckerProgram.binary GExtend).
Local Abbreviation orig:=ArithmeticStampCopyGuardedSource.origin.
Local Abbreviation ready:=ArithmeticSelectedStampLeaves.ready.
Local Abbreviation inputs:=ArithmeticSelectedDeclarationHead.inputs.
Local Abbreviation space:=ArithmeticSelectedStampPrefixSupply.space.
Local Abbreviation scopeB:=ArithmeticTypedGuardedContractumBudget.origin_bound.
Local Abbreviation budget:=ArithmeticTypedGuardedContractumBudget.bound.
Local Abbreviation raw:=ArithmeticCheckerFacts.model.
Local Abbreviation lift_slots:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Definition observers X (i:nat):=let Y:=obs X in match i with 0|5=>ArithmeticSelectedStampStorage.size Y|1|6=>selections X|2|7=>syntax_bound Y|3|8=>syntax_table Y|_=>binders X end.
Definition available P W R (s:fs):=ArithmeticGuardedContractumStore.stored (budget P W s) W R (s 11) (s 0) (s 0) (s 10) (s 9).
Lemma available_ren P W R s f:rename_formula f (available P W R s)=available (rename_parameters f P) (rn f W) (rn f R) (lift_slots f s).
Proof. unfold available;rewrite ArithmeticGuardedContractumStore.stored_ren,ArithmeticTypedGuardedContractumBudget.bound_ren;reflexivity. Qed.
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let q:=fresh in pose proof (and_right _ _ _ H) as q;get q].
Definition guarded G X n D t g l h (M:derives G (ready X)) (X0:derives G (payload X n D t g l h)):
 derives G (orig (ArithmeticSelectedStampStorage.size (obs X)) (selections X) (syntax_bound (obs X)) (syntax_table (obs X)) (binders X) n t l).
Proof.
 pose proof (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ M))) as graphs.
 apply and_intro;[exact (original_model _ _ (and_left _ _ _ M))|apply and_intro;[eapply and_left;exact graphs|apply and_intro;[eapply and_right;exact graphs|eapply and_left;eapply and_right;exact X0]]].
Defined.
Definition marked G X S1 W R U s l h b d (M:derives G (ready X)) (I:derives G (inputs S1 (prefixes X) (obs X)))
 (SP:derives G (space (prefixes X) (obs X))) (D:derives G (window (obs X) s)) (SC:derives G (scope W R s))
 (SU:derives G (raw (scopeB (obs X) (s 12)) U (Succ (scopeB (obs X) (s 12)))))
 (LX:derives G (payload X (s 0) (s 1) (s 5) (s 4) l h)) (LT:derives G (payload X (Succ (s 0)) (ext (s 1) (s 2)) (s 6) (s 9) b d)):
 derives G (available (obs X) W R s).
Proof.
 pose (P:=obs X);pose (p:=slots X W R s l h b d);pose (N:=scopeB P (s 12));pose proof (source G X S1 W R s l h b d M I SP D SC LX LT) as F.
 eapply (ArithmeticStampCopyGuardedSupply.fresh_in G p (observers X) (ArithmeticTypingOffsetParameters.substitutions (prefixes X)) N U (budget P W s));[exact F| | |].
 - apply and_intro;[exact SU|apply and_intro].
   + unfold N,scopeB,ArithmeticTypedContractumScope.source;eapply transitive;[|apply ArithmeticScopeCarrier.carrier_bound,reflexive].
     eapply transitive;[apply ArithmeticDigitBounds.extend_left|apply ArithmeticAdditionCancellation.extend_right].
   + eapply (ArithmeticTypedContractumScope.input G P (Add (s 12) (ArithmeticRankStampWitness.carrier P)) U (s 0) (s 5));[eapply and_left;exact M|exact SU|get D].
 - apply and_intro;[exact (guarded _ X _ _ _ _ _ _ M LT)|exact (guarded _ X _ _ _ _ _ _ M LX)].
 - eapply ArithmeticTypedGuardedContractumBudget.increase;exact (ArithmeticRankStampNodes.used _ _ _ _ _ _ _ _ 3 (and_left _ _ _ (and_right _ _ _ (and_left _ _ _ LX)))).
Qed.
Theorem from_typing G X S1 W R s (M:derives G (ready X)) (I:derives G (inputs S1 (prefixes X) (obs X)))
 (SP:derives G (space (prefixes X) (obs X))) (D:derives G (window (obs X) s)) (SC:derives G (scope W R s)):derives G (available (obs X) W R s).
Proof.
 eapply (ArithmeticSelectedStampJoins.pair G X (s 0) (s 1) (s 5) (s 4) (Succ (s 0)) (ext (s 1) (s 2)) (s 6) (s 9)).
 - eapply (ArithmeticSelectedStampSynthesis.synthesize _ X S1 _ _ _ (s 2) (s 3));[exact M|exact I|get D|get D|get D].
 - eapply (classified _ X S1 _ _ _ (s 7) (s 8));[exact M|exact I|get D|get D|get D].
 - intros J f m l h b d x t;rewrite available_ren;rewrite ArithmeticBinaryConstructors.binary_rename in t.
   pose proof (m _ M) as mm;rewrite ArithmeticSelectedStampLeaves.ready_ren in mm;pose proof (m _ I) as ii;rewrite ArithmeticSelectedDeclarationHead.inputs_ren in ii.
   pose proof (m _ SP) as pp;rewrite ArithmeticSelectedStampPrefixSupply.space_ren in pp;pose proof (m _ D) as dd;rewrite window_ren in dd;pose proof (m _ SC) as sc;rewrite scope_ren in sc.
   eapply (ArithmeticStampCopyGuardedAllocation.raw J (scopeB (obs (ren f X)) (rn f (s 12))));intros K v U a bU SU;rewrite available_ren;rewrite ArithmeticTypedGuardedContractumBudget.origin_bound_ren in SU.
   pose proof (a _ mm) as m2;rewrite ArithmeticSelectedStampLeaves.ready_ren in m2;pose proof (a _ ii) as i2;rewrite ArithmeticSelectedDeclarationHead.inputs_ren in i2.
   pose proof (a _ pp) as p2;rewrite ArithmeticSelectedStampPrefixSupply.space_ren in p2;pose proof (a _ dd) as d2;rewrite window_ren in d2;pose proof (a _ sc) as s2;rewrite scope_ren in s2.
   pose proof (a _ x) as y;rewrite payload_ren in y;pose proof (a _ t) as z;rewrite payload_ren,ArithmeticBinaryConstructors.binary_rename in z.
   exact (marked _ (ren v (ren f X)) (ArithmeticTypingShiftSetup.rename_parameters v (ArithmeticTypingShiftSetup.rename_parameters f S1)) (rn v (rn f W)) (rn v (rn f R)) U (lift_slots v (lift_slots f s)) (rn v l) (rn v h) (rn v b) (rn v d) m2 i2 p2 d2 s2 SU y z).
Qed.
Theorem in_scope G P s W R (M:derives G (conditions P)) (D:derives G (window P s)) (SC:derives G (scope W R s)):derives G (available P W R s).
Proof.
 eapply (ArithmeticSelectedStampSupply.supply G P);[exact M|];intros J f S1 F Z V H m;cbv zeta;intros rd sf sp tbl;rewrite available_ren.
 eapply (from_typing _ (Settings (rename_parameters f P) F Z V H) S1);
 [exact rd|exact sf|exact sp|pose proof (m _ D) as d;rewrite window_ren in d;exact d|pose proof (m _ SC) as sc;rewrite scope_ren in sc;exact sc].
Qed.
End ArithmeticTypedGuardedContractum.
Print Assumptions ArithmeticTypedGuardedContractum.in_scope.
