(** The only graded constructor lacking a corresponding normal constructor is
    the beta-root rule. Its strict argument inequality rules it out at zero. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticStructuralCallBounds ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedFacts ArithmeticNormalizedProgram ArithmeticFactTransport ArithmeticNormalConstructors ArithmeticBinaryConstructors ArithmeticReadbackImageSyntax ArithmeticReadbackNodeCases ArithmeticNormalCarrier ArithmeticRankedRedexProgram ArithmeticRankedRedexCases ArithmeticRankedRedexZeroSyntax.
Module ArithmeticRankedRedexZeroCases.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticRankedRedexProgram.ArithmeticRankedRedexProgram ArithmeticRankedRedexCases.ArithmeticRankedRedexCases ArithmeticRankedRedexZeroSyntax.ArithmeticRankedRedexZeroSyntax.
Local Abbreviation fs:=(nat->term).
Local Abbreviation nf:=ArithmeticNormalizedFacts.fact.
Local Abbreviation nq:=ArithmeticNormalizedProgram.query.
Local Abbreviation N:=ArithmeticNormalizedProgram.Normal.
Local Abbreviation A:=ArithmeticNormalizedProgram.AtomicNormal.
Local Abbreviation op:=ArithmeticReadbackImageSyntax.normal_op.
Definition bound G p (full:bool) n t (M:derives G (models p)) (CN:derives G (Le n (p 0))) (CT:derives G (Le t (p 0))):derives G (Le (nq (op full) [n;t]) (p 6)).
Proof. eapply transitive;[exact (ArithmeticNormalCarrier.field_limit G full (p 0) n t CN CT)|eapply and_right;eapply and_right;exact M]. Defined.
Definition atomic G p n t (M:derives G (models p)) (CN:derives G (Le n (p 0))) (CT:derives G (Le t (p 0))) (A0:derives G (nf (p 7) (Succ (p 6)) A [n;t])):derives G (result p n t Zero).
Proof. apply and_intro;[eapply ArithmeticNormalConstructors.atomic;[eapply and_left;eapply and_right;exact M|exact A0|exact (bound G p true n t M CN CT)]|apply imp_intro,under;exact A0]. Defined.
Definition branches G (p:fs) k (s:fs):Type:=match k with Leaf _=>unit|_=>(derives G (result p (s 1) (s 2) (first_flag k s))*derives G (result p (next (node k) (s 1)) (s 3) (second_flag k s)))%type end.
Definition assemble G p k s (M:derives G (models p)) (CN:derives G (Le (s 1) (p 0))) (CT:derives G (Le (source k s) (p 0))) (CD:derives G (Eq (s 0) Zero)) (D:derives G (constraints k s)) (F:data G k p s) (I:branches G p k s):derives G (result p (s 1) (source k s) (flag k)).
Proof.
 pose proof (and_left _ _ _ (and_right _ _ _ M)) as modn.
 pose proof (bound G p false _ _ M CN CT) as ba;pose proof (bound G p true _ _ M CN CT) as bn.
 destruct k as [v|lam|redex].
 - eapply atomic;[exact M|exact CN|exact CT|eapply ArithmeticNormalConstructors.leaf;[exact modn|exact F|exact ba]].
 - destruct I as [L R];destruct lam.
   + apply and_intro;[eapply (ArithmeticNormalConstructors.node G LamNode);[exact modn|eapply and_left;exact L|eapply and_left;exact R|exact bn]|].
     apply imp_intro,false_elim;eapply imp_elim;[apply arithmetic,successor_nonzero|apply here].
   + eapply atomic;[exact M|exact CN|exact CT|eapply (ArithmeticNormalConstructors.node G PiNode);[exact modn|eapply and_left;exact L|eapply and_left;exact R|exact ba]].
 - destruct redex.
   + apply false_elim;eapply imp_elim;[exact (successor_impossible G (s 7))|eapply transitive;[eapply and_left;exact D|]].
     eapply transitive;[eapply right_equality;[exact CD|eapply and_left;do 2 eapply and_right;exact D]|apply zero].
   + destruct I as [L R];eapply atomic;[exact M|exact CN|exact CT|eapply (ArithmeticNormalConstructors.node G AppNode);[exact modn| |eapply and_left;exact R|exact ba]].
     eapply imp_elim;[eapply and_right;exact L|apply eq_reflexivity].
Defined.
Definition change_result G p n N' t T' h H' (EN:derives G (Eq n N')) (ET:derives G (Eq t T')) (EH:derives G (Eq h H')) (Z:derives G (result p n t h)):derives G (result p N' T' H').
Proof.
 apply and_intro;[eapply ArithmeticFactTransport.transport;[|eapply and_left;exact Z];split;[exact EN|split;[exact ET|exact tt]]|].
 apply imp_intro;eapply ArithmeticFactTransport.transport;[|eapply imp_elim;[apply under;eapply and_right;exact Z|eapply transitivity;[apply under;exact EH|apply here]]];split;[apply under;exact EN|split;[apply under;exact ET|exact tt]].
Defined.
End ArithmeticRankedRedexZeroCases.
Print Assumptions ArithmeticRankedRedexZeroCases.assemble.
