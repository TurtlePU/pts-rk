(** All original normal typings produce one common decoration with actual
    lexical agreement at every binder, including binders inside annotations. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticDomainDeductions ArithmeticInductionSyntax ArithmeticFactTransport ArithmeticRankStampRequest ArithmeticRankStampTransport
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticWorkerBodyLabelledLambda ArithmeticCheckerProgram
 ArithmeticRankStampWitness ArithmeticRankStampInduction ArithmeticRankStampTypingView ArithmeticSelectedStampWitness ArithmeticSelectedStampLeaves
 ArithmeticSelectedStampInduction ArithmeticSelectedStampTyping ArithmeticSelectedStampJoins ArithmeticSelectedDeclarationHead ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticSelectedStampSynthesis.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax.ArithmeticHereditaryNormalSyntax
 ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax ArithmeticWorkerBodyLabelledLambda.ArithmeticWorkerBodyLabelledLambda
 ArithmeticRankStampRequest.ArithmeticRankStampRequest ArithmeticSelectedStampWitness.ArithmeticSelectedStampWitness
 ArithmeticSelectedStampInduction.ArithmeticSelectedStampInduction ArithmeticRankStampTypingView.ArithmeticRankStampTypingView.
Local Abbreviation ready:=ArithmeticSelectedStampLeaves.ready.
Local Abbreviation asking:=ArithmeticSelectedStampTyping.asking.
Local Abbreviation rn:=rename_term.
Definition line G X S1 t s (M:derives G (ready X)) (H:derives G (ArithmeticSelectedDeclarationHead.inputs S1 (prefixes X) (obs X)))
 (IH:derives G (prior X t)) (BG:derives G (Le (s 3) (ArithmeticRankStampWitness.width (obs X))))
 (I:derives G (ArithmeticRankStampInduction.input (obs X) t s)):derives G (output X (s 0) (s 1) t (s 3)).
Proof.
 eapply (invert G (obs X) (s 0) (s 1) t (s 2));[exact (and_left _ _ _ M)|exact (and_left _ _ _ (and_right _ _ _ I))|].
 intros K f m k p en ed et eT data;rewrite output_ren.
 pose (Q:=ren f X);pose (P:=obs Q);pose (ss:=ArithmeticSuperdevelopmentSubstitutionInduction.ren f s);pose (g:=ss 3).
 pose proof (m _ M) as mm;rewrite ArithmeticSelectedStampLeaves.ready_ren in mm;pose proof (m _ H) as hh;rewrite ArithmeticSelectedDeclarationHead.inputs_ren in hh.
 pose proof (m _ IH) as ih;rewrite prior_ren in ih;pose proof (m _ I) as A;rewrite ArithmeticRankStampInduction.input_ren in A.
 assert (bg:derives K (Le g (ArithmeticRankStampWitness.width P))) by exact (m _ BG).
 assert (nt:derives K (normal P (p 0) (subject k p))).
 { eapply ArithmeticFactTransport.transport;[|exact (and_left _ _ _ A)];split;[apply symmetry;exact en|split;[apply symmetry;exact et|exact tt]]. }
 assert (ty:derives K (typing P (p 0) (p 1) (subject k p) (classifier k p))).
 { eapply ArithmeticFactTransport.transport;[|exact (and_left _ _ _ (and_right _ _ _ A))];repeat split;first [apply symmetry;assumption|exact tt]. }
 assert (rq:derives K (asking P (p 0) (p 1) (classifier k p) g ss)).
 { eapply ArithmeticRankStampTransport.at_request;[apply symmetry;exact en|apply symmetry;exact ed|apply symmetry;exact eT|exact (and_right _ _ _ (and_right _ _ _ A))]. }
 eapply ArithmeticSelectedStampJoins.transport;[exact en|exact ed|exact et|apply eq_reflexivity|].
 destruct k.
 - eapply ArithmeticSelectedStampJoins.transport;[apply eq_reflexivity|apply eq_reflexivity|apply eq_reflexivity|apply symmetry;eapply at_sort;[exact (and_left _ _ _ mm)|exact rq]|].
   exact (ArithmeticSelectedStampLeaves.sort _ Q _ _ _ _ mm ty nt).
 - eapply ArithmeticSelectedStampLeaves.variable;[exact mm|exact bg|exact ty|exact nt|exact data|exact rq].
 - destruct data as [[[a b] i] rd];eapply ArithmeticSelectedStampTyping.product;[exact mm|exact hh|exact ih|exact et|exact nt|exact ty|exact a|exact b|exact i|exact rd|exact rq].
 - destruct data as [[[[a rd] u] v] y];eapply ArithmeticSelectedStampTyping.lambda;[exact mm|exact hh|exact ih|exact et|exact nt|exact ty|exact a|exact rd|exact u|exact v|exact y|exact bg|exact rq].
 - destruct data as [[[[[fn y] l] r] c] d];eapply ArithmeticSelectedStampTyping.application;[exact mm|exact ih|exact et|exact nt|exact ty|exact fn|exact y|exact l|exact r|exact c|exact d|exact rq].
Qed.
Theorem rows G X S1 (M:derives G (ready X)) (H:derives G (ArithmeticSelectedDeclarationHead.inputs S1 (prefixes X) (obs X))):
 derives G (All (property X)).
Proof. apply all_rows;intros K f m t s h b a;eapply line;[pose proof (m _ M) as mm;rewrite ArithmeticSelectedStampLeaves.ready_ren in mm;exact mm|
 pose proof (m _ H) as hh;rewrite ArithmeticSelectedDeclarationHead.inputs_ren in hh;exact hh|exact h|apply b;lia|exact a]. Qed.
Theorem synthesize G X S1 n D t T c v (M:derives G (ready X)) (H:derives G (ArithmeticSelectedDeclarationHead.inputs S1 (prefixes X) (obs X)))
 (N:derives G (normal (obs X) n t)) (TY:derives G (typing (obs X) n D t T)) (S0:derives G (sorted (obs X) n D T c v)):
 derives G (output X n D t v).
Proof. pose proof (rows G X S1 M H) as all.
 eapply (ArithmeticSelectedStampTyping.classified _ X (Succ t));[|apply reflexive|exact N|exact TY|exact S0].
 unfold prior,ArithmeticInductionSyntax.before;apply all_intro,imp_intro,imp_intro;do 2 apply under;exact (ArithmeticDomainDeductions.fresh_all G _ all).
Qed.
End ArithmeticSelectedStampSynthesis.
Print Assumptions ArithmeticSelectedStampSynthesis.rows.
Print Assumptions ArithmeticSelectedStampSynthesis.synthesize.
