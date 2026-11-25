(** The two normal children of a typed beta contraction supply the precise
    input stamps for raw substitution. Selection at zero uses the actual
    classifier of the newly bound variable. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticDomainDeductions ArithmeticInductionSyntax ArithmeticFactTransport ArithmeticSelectedStampInduction ArithmeticSelectedStampTyping ArithmeticArgumentPruning ArithmeticOrderDeductions ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticIteratedEnvironmentBounds ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticWorkerBodyLabelledLambda ArithmeticBinaryConstructors
 ArithmeticTypingOffsetParameters ArithmeticTypingOffsetModels ArithmeticTypingOffsetCarrier ArithmeticTypingShiftSetup ArithmeticTypedSourceTransfer
 ArithmeticSelectedDeclarationTransport ArithmeticSelectedDeclarationHead ArithmeticSelectedStampPrefixSupply ArithmeticSelectedStampSupply ArithmeticSelectedStampLeaves
 ArithmeticSelectedStampWitness ArithmeticSelectedStampStorage ArithmeticSelectedStampSynthesis ArithmeticSelectedStampJoins ArithmeticRankStampWitness ArithmeticRankStampNodes
 ArithmeticRankStampChildren ArithmeticRankedSubstitutionSupply ArithmeticContractumStampStore ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticRankedSubstitutionBudget.
Module ArithmeticTypedContractumStamps.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax.ArithmeticHereditaryNormalSyntax
 ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax ArithmeticWorkerBodyLabelledLambda.ArithmeticWorkerBodyLabelledLambda
 ArithmeticSelectedStampWitness.ArithmeticSelectedStampWitness ArithmeticContractumStampStore.ArithmeticContractumStampStore.
Local Abbreviation fs:=(nat->term).
Local Abbreviation raw:=ArithmeticCheckerFacts.model.
Local Abbreviation fact:=ArithmeticCheckerFacts.fact.
Local Abbreviation rn:=rename_term.
Local Abbreviation lift_slots:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Abbreviation Ext:=(binary GExtend).
Local Abbreviation carrier:=ArithmeticRankStampWitness.carrier.
Local Abbreviation ready:=ArithmeticSelectedStampLeaves.ready.
Local Abbreviation space:=ArithmeticSelectedStampPrefixSupply.space.
Local Abbreviation inputs:=ArithmeticSelectedDeclarationHead.inputs.
Local Abbreviation ofsub:=ArithmeticTypingOffsetParameters.substitutions.
Definition classifier P n D T c v:=Or (sorted P n D T c v) (And (Eq T (unary TSort c)) (Eq v Zero)).
Lemma classifier_ren P n D T c v f:rename_formula f (classifier P n D T c v)=classifier (rename_parameters f P) (rn f n) (rn f D) (rn f T) (rn f c) (rn f v).
Proof. unfold classifier;cbn [rename_formula];rewrite sorted_rename,ArithmeticArgumentPruning.unary_rename;reflexivity. Qed.
Definition classified G X S1 n D t T c v (M:derives G (ready X)) (I:derives G (inputs S1 (prefixes X) (obs X)))
 (N:derives G (normal (obs X) n t)) (TY:derives G (typing (obs X) n D t T)) (V:derives G (classifier (obs X) n D T c v)):derives G (output X n D t v).
Proof. eapply or_elim;[exact V|eapply (ArithmeticSelectedStampSynthesis.synthesize _ X S1 n D t T c v);[apply under;exact M|apply under;exact I|apply under;exact N|apply under;exact TY|apply here]|].
 eapply (ArithmeticSelectedStampJoins.transport _ X n D t Zero);[apply eq_reflexivity|apply eq_reflexivity|apply eq_reflexivity|apply ArithmeticEquality.symmetry;eapply and_right;apply here|].
 eapply (ArithmeticSelectedStampTyping.top _ X (Succ t) n D t c);[|apply reflexive|apply under;exact N|].
 - apply under;unfold ArithmeticSelectedStampInduction.prior,ArithmeticInductionSyntax.before;apply all_intro,imp_intro,imp_intro;do 2 apply under.
   exact (ArithmeticDomainDeductions.fresh_all G _ (ArithmeticSelectedStampSynthesis.rows G X S1 M I)).
 - eapply ArithmeticFactTransport.transport;[|apply under;exact TY];repeat split;first [apply eq_reflexivity|eapply and_left;apply here|exact tt].
Defined.
(** Input fields are depth, context, domain, domain sort and grade, argument,
    body, body classifier, its sort and grade, result, cap, raw bound/table. *)
Definition window P (s:fs):=And (normal P (s 0) (s 2)) (And (sorted P (s 0) (s 1) (s 2) (s 3) (s 4))
 (And (normal P (s 0) (s 5)) (And (typing P (s 0) (s 1) (s 5) (s 2))
 (And (normal P (Succ (s 0)) (s 6)) (And (typing P (Succ (s 0)) (Ext (s 1) (s 2)) (s 6) (s 7))
 (And (classifier P (Succ (s 0)) (Ext (s 1) (s 2)) (s 7) (s 8) (s 9))
 (And (Le (s 4) (s 11)) (And (raw (s 12) (s 13) (Succ (s 12))) (fact (s 13) (Succ (s 12)) Substitute [Zero;s 5;s 6;s 10]))))))))).
Lemma window_ren P s f:rename_formula f (window P s)=window (rename_parameters f P) (lift_slots f s).
Proof. unfold window;cbn [rename_formula];rewrite !normal_rename,!typing_rename,sorted_rename,classifier_ren,ArithmeticCheckerFacts.model_rename,ArithmeticCheckerFacts.fact_rename,ArithmeticBinaryConstructors.binary_rename;reflexivity. Qed.
Definition scope W R (s:fs):=And (raw W R (Succ W)) (fact R (Succ W) Scope [s 0;s 10]).
Lemma scope_ren W R s f:rename_formula f (scope W R s)=scope (rn f W) (rn f R) (lift_slots f s).
Proof. unfold scope;cbn [rename_formula];rewrite ArithmeticCheckerFacts.model_rename,ArithmeticCheckerFacts.fact_rename;reflexivity. Qed.
Definition slots X W R (s:fs) l h b d (i:nat):=let Y:=obs X in match i with
 |0|22=>carrier Y|1|23=>ranks X|2|21|24=>syntax_table Y|3|25=>Succ (syntax_bound Y)|6=>R|7=>W
 |9=>s 11|10=>s 4|11=>l|12=>h|13=>s 12|14=>s 13|17=>s 5|18=>ArithmeticSelectedStampStorage.size Y|19=>selections X
 |20=>syntax_bound Y|26|35=>s 0|29=>Succ (s 0)|30=>s 6|31=>b|32=>s 9|33=>d|36=>s 10|_=>Zero end.
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let q:=fresh in pose proof (and_right _ _ _ H) as q;get q].
Definition source G X S1 W R s l h b d (M:derives G (ready X)) (I:derives G (inputs S1 (prefixes X) (obs X)))
 (SP:derives G (space (prefixes X) (obs X))) (D:derives G (window (obs X) s)) (SC:derives G (scope W R s))
 (LX:derives G (payload X (s 0) (s 1) (s 5) (s 4) l h))
 (LT:derives G (payload X (Succ (s 0)) (Ext (s 1) (s 2)) (s 6) (s 9) b d)):
 ArithmeticRankedSubstitutionSupply.source G (slots X W R s l h b d) (ofsub (prefixes X)).
Proof.
 pose (P:=obs X);pose (F:=prefixes X).
 pose proof (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ M))) as fr.
 pose proof (and_left _ _ _ fr) as mf;pose proof (and_left _ _ _ (and_right _ _ _ fr)) as inc.
 assert (xs:derives G (typing P (s 0) (s 1) (s 5) (s 2))) by get D.
 assert (ss:derives G (sorted P (s 0) (s 1) (s 2) (s 3) (s 4))) by get D.
 constructor.
 - exact (ArithmeticTypingOffsetModels.substitution_conditions _ F mf).
 - exact SP.
 - eapply (ArithmeticTypingOffsetModels.scope_input_fact _ F Scope [s 0;s 5]);[exact mf|].
   eapply (ArithmeticTypingOffsetCarrier.typed_subject _ F (s 0) (s 1) (s 5) (s 2));[exact mf|
   exact (ArithmeticTypedSourceTransfer.auxiliary _ P (ArithmeticSelectedDeclarationTransport.source F) ArithmeticNormalizedProgram.Typing _ inc xs)].
 - get M.
 - exact (and_left _ _ _ (and_right _ _ _ (and_left _ _ _ LX))).
 - apply zero.
 - apply imp_intro,under;get D.
 - get M.
 - exact (and_left _ _ _ (and_right _ _ _ (and_left _ _ _ LT))).
 - apply zero.
 - eapply and_left;exact (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ M))).
 - exact (original_model _ P (and_left _ _ _ M)).
 - eapply (ArithmeticSelectedStampWitness.choose _ X (Succ (s 0)) (Ext (s 1) (s 2)) (s 6) b Zero (s 4));
   [exact (and_right _ _ _ (and_right _ _ _ LT))|apply zero|exact (ArithmeticRankStampChildren.num_width _ P _ _ 1 (and_right _ _ _ ss))|apply zero|
   eapply (ArithmeticSelectedDeclarationHead.introduce _ S1 F P (s 0) (s 1) (s 2) (s 3) (s 4));[exact I|get D|exact ss]].
 - get D.
 - get D.
 - eapply and_left;exact SC.
 - eapply and_right;exact SC.
Defined.
Definition available P W R (s:fs):=stored (ceiling (carrier P) W (s 11)) W R (s 11) (s 0) (s 10) (s 9).
Lemma available_ren P W R s f:rename_formula f (available P W R s)=available (rename_parameters f P) (rn f W) (rn f R) (lift_slots f s).
Proof. unfold available;rewrite stored_ren,ceiling_ren;change (rn f (carrier P)) with (carrier (rename_parameters f P));reflexivity. Qed.
Definition marked G X S1 W R s l h b d (M:derives G (ready X)) (I:derives G (inputs S1 (prefixes X) (obs X)))
 (SP:derives G (space (prefixes X) (obs X))) (D:derives G (window (obs X) s)) (SC:derives G (scope W R s))
 (LX:derives G (payload X (s 0) (s 1) (s 5) (s 4) l h))
 (LT:derives G (payload X (Succ (s 0)) (Ext (s 1) (s 2)) (s 6) (s 9) b d)):
 derives G (available (obs X) W R s).
Proof. pose (p:=slots X W R s l h b d);pose (C:=carrier (obs X)).
 pose proof (source G X S1 W R s l h b d M I SP D SC LX LT) as F.
 pose proof (ArithmeticRankStampNodes.used _ _ _ _ _ _ _ _ 3 (and_left _ _ _ (and_right _ _ _ (and_left _ _ _ LX)))) as L.
 pose proof (ArithmeticContractumStampStore.bound G C W (s 11) l L) as bb.
 eapply (store _ p (ofsub (prefixes X)));[exact F|eapply transitive;[exact bb|apply ArithmeticAdditionCancellation.extend_right]|
 eapply transitive;[apply ArithmeticIteratedEnvironmentBounds.capacity_monotone;exact bb|apply ArithmeticDigitBounds.extend_left]].
Qed.
Theorem from_typing G X S1 W R s (M:derives G (ready X)) (I:derives G (inputs S1 (prefixes X) (obs X)))
 (SP:derives G (space (prefixes X) (obs X))) (D:derives G (window (obs X) s)) (SC:derives G (scope W R s)):derives G (available (obs X) W R s).
Proof.
 eapply (ArithmeticSelectedStampJoins.pair G X (s 0) (s 1) (s 5) (s 4) (Succ (s 0)) (Ext (s 1) (s 2)) (s 6) (s 9)).
 - eapply (ArithmeticSelectedStampSynthesis.synthesize _ X S1 _ _ _ (s 2) (s 3));[exact M|exact I|get D|get D|get D].
 - eapply (classified _ X S1 _ _ _ (s 7) (s 8));[exact M|exact I|get D|get D|get D].
 - intros J f m l h b d x t;rewrite available_ren;rewrite ArithmeticBinaryConstructors.binary_rename in t.
   pose proof (m _ M) as mm;rewrite ArithmeticSelectedStampLeaves.ready_ren in mm;pose proof (m _ I) as ii;rewrite ArithmeticSelectedDeclarationHead.inputs_ren in ii.
   pose proof (m _ SP) as pp;rewrite ArithmeticSelectedStampPrefixSupply.space_ren in pp;pose proof (m _ D) as dd;rewrite window_ren in dd;pose proof (m _ SC) as sc;rewrite scope_ren in sc.
   exact (marked _ (ren f X) (ArithmeticTypingShiftSetup.rename_parameters f S1) (rn f W) (rn f R) (lift_slots f s) l h b d mm ii pp dd sc x t).
Qed.
End ArithmeticTypedContractumStamps.
Print Assumptions ArithmeticTypedContractumStamps.from_typing.
