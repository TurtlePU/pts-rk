(** Recursively typed, synchronized marks for all normalized source subjects.

 All original normal typings produce one common decoration with actual
    lexical agreement at every binder, including binders inside annotations. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticDomainDeductions ArithmeticInductionSyntax ArithmeticFactTransport ArithmeticRankStampRequest ArithmeticRankStampTransport
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticWorkerBodyLabelledLambda ArithmeticCheckerProgram
 ArithmeticRankStampWitness ArithmeticRankStampInduction ArithmeticRankStampTypingView ArithmeticSelectedStampWitness ArithmeticSelectedStampLeaves
 ArithmeticSelectedStampInduction ArithmeticSelectedStampTyping ArithmeticSelectedStampJoins ArithmeticSelectedDeclarationHead ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticFusedSelectedTypedMarkWitness ArithmeticFusedSelectedTypedMarkInduction ArithmeticFusedSelectedTypedMarkJoin ArithmeticFusedSelectedTypedMarkTyping ArithmeticFusedSelectedTypedMarkTable.

Module ArithmeticFusedSelectedTypedMarkSynthesis.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax.ArithmeticHereditaryNormalSyntax
 ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax ArithmeticWorkerBodyLabelledLambda.ArithmeticWorkerBodyLabelledLambda
 ArithmeticRankStampRequest.ArithmeticRankStampRequest ArithmeticSelectedStampWitness.ArithmeticSelectedStampWitness
 ArithmeticFusedSelectedTypedMarkInduction.ArithmeticFusedSelectedTypedMarkInduction ArithmeticFusedSelectedTypedMarkWitness.ArithmeticFusedSelectedTypedMarkWitness ArithmeticRankStampTypingView.ArithmeticRankStampTypingView.
Local Abbreviation ready:=ArithmeticSelectedStampLeaves.ready.
Local Abbreviation asking:=ArithmeticSelectedStampTyping.asking.
Local Abbreviation rn:=rename_term.
Local Abbreviation model:=ArithmeticFusedSelectedTypedMarkTable.model.
Definition line G X S1 Z t s (M:derives G (ready X)) (H:derives G (ArithmeticSelectedDeclarationHead.inputs S1 (prefixes X) (obs X)))
 (graph:derives G(model X Z))(IH:derives G (prior X Z t)) (BG:derives G (Le (s 3) (ArithmeticRankStampWitness.width (obs X))))
 (I:derives G (ArithmeticRankStampInduction.input (obs X) t s)):derives G (output X Z (s 0) (s 1) t (s 2) (s 3)).
Proof.
 eapply (invert G (obs X) (s 0) (s 1) t (s 2));[exact (and_left _ _ _ M)|exact (and_left _ _ _ (and_right _ _ _ I))|].
 intros K f m k p en ed et eT data;rewrite output_ren.
 pose (Q:=ren f X);pose (P:=obs Q);pose (ss:=ArithmeticSuperdevelopmentSubstitutionInduction.ren f s);pose (g:=ss 3).
 pose proof (m _ M) as mm;rewrite ArithmeticSelectedStampLeaves.ready_ren in mm;pose proof (m _ H) as hh;rewrite ArithmeticSelectedDeclarationHead.inputs_ren in hh.
 pose proof (m _ graph)as table;rewrite ArithmeticFusedSelectedTypedMarkTable.model_ren in table.
 pose proof (m _ IH) as ih;rewrite prior_ren in ih;pose proof (m _ I) as A;rewrite ArithmeticRankStampInduction.input_ren in A.
 assert (bg:derives K (Le g (ArithmeticRankStampWitness.width P))) by exact (m _ BG).
 assert (nt:derives K (normal P (p 0) (subject k p))).
 { eapply ArithmeticFactTransport.transport;[|exact (and_left _ _ _ A)];split;[apply symmetry;exact en|split;[apply symmetry;exact et|exact tt]]. }
 assert (ty:derives K (typing P (p 0) (p 1) (subject k p) (classifier k p))).
 { eapply ArithmeticFactTransport.transport;[|exact (and_left _ _ _ (and_right _ _ _ A))];repeat split;first [apply symmetry;assumption|exact tt]. }
 assert (rq:derives K (asking P (p 0) (p 1) (classifier k p) g ss)).
 { eapply ArithmeticRankStampTransport.at_request;[apply symmetry;exact en|apply symmetry;exact ed|apply symmetry;exact eT|exact (and_right _ _ _ (and_right _ _ _ A))]. }
 eapply transport;[exact en|exact ed|exact et|exact eT|apply eq_reflexivity|].
 destruct k.
 - eapply transport;[apply eq_reflexivity|apply eq_reflexivity|apply eq_reflexivity|apply eq_reflexivity|apply symmetry;eapply at_sort;[exact (and_left _ _ _ mm)|exact rq]|].
   eapply(ArithmeticFusedSelectedTypedMarkTyping.leaf K Q(rn f Z)false);[exact table|exact ty|exact(ArithmeticSelectedStampLeaves.sort _ Q _ _ _ _ mm ty nt)].
 - eapply(ArithmeticFusedSelectedTypedMarkTyping.leaf K Q(rn f Z)true);[exact table|exact ty|].
   eapply ArithmeticSelectedStampLeaves.variable;[exact mm|exact bg|exact ty|exact nt|exact data|exact rq].
 - destruct data as [[[a b] i] rd];eapply ArithmeticFusedSelectedTypedMarkTyping.product;[exact mm|exact hh|exact table|exact ih|exact et|exact nt|exact ty|exact a|exact b|exact i|exact rd|exact rq].
 - destruct data as [[[[a rd] u] v] y];eapply ArithmeticFusedSelectedTypedMarkTyping.lambda;[exact mm|exact hh|exact table|exact ih|exact et|exact nt|exact ty|exact a|exact rd|exact u|exact v|exact y|exact bg|exact rq].
 - eapply ArithmeticFusedSelectedTypedMarkTyping.application;[exact mm|exact hh|exact table|exact ih|exact et|exact nt|exact ty|exact rq].
Qed.
Theorem rows G X S1 Z (graph:derives G(model X Z))(M:derives G (ready X)) (H:derives G (ArithmeticSelectedDeclarationHead.inputs S1 (prefixes X) (obs X))):
 derives G (All (property X Z)).
Proof. apply all_rows;intros K f m t s h b a;eapply line;[pose proof (m _ M) as mm;rewrite ArithmeticSelectedStampLeaves.ready_ren in mm;exact mm|
 pose proof (m _ H) as hh;rewrite ArithmeticSelectedDeclarationHead.inputs_ren in hh;exact hh|pose proof(m _ graph)as a0;rewrite ArithmeticFusedSelectedTypedMarkTable.model_ren in a0;exact a0|exact h|apply b;lia|exact a]. Qed.
Theorem synthesize G X S1 Z n D t T c v (graph:derives G(model X Z)) (M:derives G (ready X)) (H:derives G (ArithmeticSelectedDeclarationHead.inputs S1 (prefixes X) (obs X)))
 (N:derives G (normal (obs X) n t)) (TY:derives G (typing (obs X) n D t T)) (S0:derives G (sorted (obs X) n D T c v)):
 derives G (output X Z n D t T v).
Proof. pose proof (rows G X S1 Z graph M H) as all.
 eapply (ArithmeticFusedSelectedTypedMarkTyping.classified _ X Z (Succ t));[|apply reflexive|exact N|exact TY|exact S0].
 unfold prior,ArithmeticInductionSyntax.before;apply all_intro,imp_intro,imp_intro;do 2 apply under;exact (ArithmeticDomainDeductions.fresh_all G _ all).
Qed.
End ArithmeticFusedSelectedTypedMarkSynthesis.
Print Assumptions ArithmeticFusedSelectedTypedMarkSynthesis.rows.
Print Assumptions ArithmeticFusedSelectedTypedMarkSynthesis.synthesize.
