(** Uniform room for one comparison clause and transport under local witnesses. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticTermTowerBounds ArithmeticFormulaActions ArithmeticCheckerFacts ArithmeticCheckerProgram ArithmeticWorkerBodyParallelProgram ArithmeticBinaryConstructors ArithmeticFactTransport ArithmeticSuperdevelopment ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticSuperdevelopmentSubstitutionCases ArithmeticSuperdevelopmentSubstitutionRules ArithmeticSuperdevelopmentTriangleSyntax ArithmeticSuperdevelopmentTriangleNode ArithmeticParallelPassObservation ArithmeticParallelPassViewSyntax ArithmeticSuperdevelopmentPass ArithmeticFusedZeroFrameWitnesses.
Module ArithmeticSuperdevelopmentTriangleInputs.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticSuperdevelopmentSubstitutionCases.ArithmeticSuperdevelopmentSubstitutionCases ArithmeticSuperdevelopmentSubstitutionRules.ArithmeticSuperdevelopmentSubstitutionRules ArithmeticSuperdevelopmentTriangleSyntax.ArithmeticSuperdevelopmentTriangleSyntax.
Local Abbreviation pass:=ArithmeticWorkerBodyParallelProgram.pass.
Local Abbreviation ob:=ArithmeticParallelPassObservation.obs.
Local Abbreviation query:=ArithmeticWorkerBodyParallelProgram.query.
Local Abbreviation move:=ArithmeticFusedZeroFrameWitnesses.move.
Definition data_src G p a (B:derives G (Le a (p 0))):derives G (Le a (data_bound p)).
Proof. eapply transitive;[exact B|apply ArithmeticAdditionCancellation.extend_right]. Defined.
Definition data_obs G p n t u j (F:derives G (ob (greedy p) n t u)):derives G (Le (nth j [n;t;u] Zero) (data_bound p)).
Proof. eapply transitive;[exact (ArithmeticParallelPassViewSyntax.field G (greedy p) n t u j F)|apply ArithmeticDigitBounds.extend_left]. Defined.
Definition room G p n t u v (H:derives G (setup p)) (E:derives G (observed p n t u)) (O:derives G (ob (greedy p) n t v)):
 derives G (Le (query n u v) (p 4)).
Proof. eapply query_room;[do 5 eapply and_right;exact H|apply data_src,reflects;exact (field_bound G (p 1) (Succ (p 0)) Context [n;t;u] 0 E)|apply data_src,reflects;exact (field_bound G (p 1) (Succ (p 0)) Context [n;t;u] 2 E)|exact (data_obs G p n t v 2 O)]. Defined.
Definition identity G p n t v (H:derives G (setup p)) (E:derives G (observed p n t t)) (O:derives G (ob (greedy p) n t v)):
 derives G (pass (p 4) (p 5) n t v).
Proof.
 pose proof (room G p n t t v H E O) as B.
 pose proof (and_left _ _ _ (and_right _ _ _ H)) as frame.
 pose proof (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ H))) as M.
 pose proof (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ H)))) as C.
 pose proof (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ H))))) as I.
 eapply or_elim;[exact O| |].
 - match goal with |-derives (?F::?K) _=>pose proof (and_right _ _ _ (here K F)) as EQ end.
   eapply ArithmeticSuperdevelopmentTriangleNode.output;[exact EQ|eapply ArithmeticSuperdevelopment.refl;[apply under;exact M|eapply ArithmeticSuperdevelopmentTriangleNode.output_room;[apply symmetry;exact EQ|apply under;exact B]]].
 - eapply ArithmeticSuperdevelopmentPass.from_pass;[|apply under;exact C|apply under;exact I|apply under;do 2 eapply and_right;exact frame|apply under;exact M|apply here].
   eapply transitive;[|do 5 eapply and_right;apply under;exact H].
   eapply transitive;[|apply ArithmeticTermTowerBounds.increasing].
   eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|apply ArithmeticDigitBounds.extend_left].
Defined.
Lemma claim_rename p n t u f:rename_formula f (claim p n t u)=claim (ren f p) (rename_term f n) (rename_term f t) (rename_term f u).
Proof. exact (test_rename triangle p n t u f). Qed.
Lemma input_rename k s f:rename_term f (input k s)=input k (ren f s).
Proof. destruct k;try reflexivity;apply binary_rename. Qed.
Lemma output_rename k s f:rename_term f (output k s)=output k (ren f s).
Proof. destruct k;try reflexivity;apply binary_rename. Qed.
Lemma left_rename k s f:rename_term f (left k s)=left k (ren f s).
Proof. destruct k;try reflexivity;apply binary_rename. Qed.
Definition locals G k (s:nat->term) (V:term):=forall i,i<arity k->derives G (Le (s i) V).
Definition local_move G K f (mv:move G K f) k s V (B:locals G k s V):locals K k (ren f s) (rename_term f V).
Proof. intros i Hi;exact (mv _ (B i Hi)). Defined.
Definition raw_move G K f (mv:move G K f) k p s (H:raw G k p s):raw K k (ren f p) (ren f s).
Proof. destruct k;[exact tt| | | |]. all: destruct H as [l [r e]];
 pose proof (mv _ l) as F;pose proof (mv _ r) as A;unfold observed in F,A;rewrite ArithmeticWorkerBodyParallelProgram.pass_rename,left_rename in F;rewrite ArithmeticWorkerBodyParallelProgram.pass_rename,next_rename in A;
 split;[exact F|split;[exact A|first [exact tt|pose proof (mv _ e) as E;unfold external in E;rewrite fact_rename in E;exact E]]].
Defined.
Definition ih_move G K f (mv:move G K f) k p s (H:mapped G triangle k p s):mapped K triangle k (ren f p) (ren f s).
Proof. destruct k;[exact tt| | | |]. all: destruct H as [l r];pose proof (mv _ l) as F;pose proof (mv _ r) as A;
 change (test triangle) with claim in F,A;rewrite claim_rename,left_rename in F;rewrite claim_rename,next_rename in A;split;assumption. Defined.
End ArithmeticSuperdevelopmentTriangleInputs.
Print Assumptions ArithmeticSuperdevelopmentTriangleInputs.identity.
