(** Opening an actual contracting pass and the actual returned lambda
    supplies the complete numerical contraction frame. Both discarded
    recursive outputs use the common history scope table. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticFormulaActions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticRankedRedexProgram ArithmeticRankedRedexCases ArithmeticRankedNormalCap ArithmeticUniformStampObservers ArithmeticUniformSweepSite ArithmeticUniformSweepProvenance ArithmeticUniformSweepBetaSource ArithmeticUniformSweepFamily ArithmeticUniformSweepWitness ArithmeticUniformLambdaView ArithmeticParallelPassViewSyntax ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticUniformSweepCall.
Import ArithmeticRankedRedexProgram.ArithmeticRankedRedexProgram ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticRankedRedexCases.ArithmeticRankedRedexCases ArithmeticUniformSweepSite.ArithmeticUniformSweepSite ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation fs:=(nat->term).
Local Abbreviation rn:=rename_term.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation rules:=ArithmeticUniformSweepProvenance.rules.
Local Abbreviation parts:=ArithmeticUniformLambdaView.parts.
Local Abbreviation details:=ArithmeticParallelPassViewSyntax.details.
Local Abbreviation contracted:=ArithmeticParallelPassViewSyntax.contracted.
Local Abbreviation ready:=ArithmeticUniformSweepFamily.ready.
Local Abbreviation lam:=(binary TLam).
Definition fields (q:fs) a b l h y r j u ll rr x z c i k i0:=nth i0 [q 2;q 1;a;b;l;h;y;r;j;u;ll;rr;x;z;c;i;k] Zero.
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let q:=fresh in pose proof (and_right _ _ _ H) as q;get q].
Definition install G A p q d old s u an bod y l r h j ll rr x z c i k P (laws:rules A) (S:site G A p q d (Application old) s u)
 (D:derives G (details q AppNode (s 1) (s 2) (s 3) u (lam an bod) y)) (V:derives G (results A p d (Application old) s (lam an bod) y l r h j))
 (C:derives G (contracted q bod y u)) (F:derives G (parts p d (s 1) an bod l (s 6) ll rr x z c i k)) (P0:derives G (ready p P)):
 derives G (answer A p d (Application old) s u).
Proof.
 pose (w:=fields q an bod l h y r j u ll rr x z c i k).
 eapply (ArithmeticUniformSweepProvenance.contracted G A p q d old s w P laws S);[apply and_intro;[apply eq_reflexivity|apply and_intro;[apply eq_reflexivity|exact D]]|exact V|constructor].
 - get (supplied0 S).
 - exact P0.
 - exact (clauses S).
 - eapply right_equality;[exact (cap S)|apply reflexive].
 - get (supplied0 S).
 - eapply and_left;eapply and_left;eapply and_right;exact (supplied0 S).
 - exact C.
 - eapply (right_scope _ _ _ _ _ false old _ _ _ S);get D.
 - exact (destination _ _ _ _ _ _ _ (supplied0 S) (source_scoped S) (real S)).
 - get (and_left _ _ _ V).
 - get (and_right _ _ _ V).
 - exact F.
Qed.
Definition with_parts G A p q d old s u an bod y l r h j ll rr x z c i k (laws:rules A) (S:site G A p q d (Application old) s u)
 (D:derives G (details q AppNode (s 1) (s 2) (s 3) u (lam an bod) y)) (V:derives G (results A p d (Application old) s (lam an bod) y l r h j))
 (C:derives G (contracted q bod y u)) (F:derives G (parts p d (s 1) an bod l (s 6) ll rr x z c i k)):
 derives G (answer A p d (Application old) s u).
Proof.
 eapply (ArithmeticUniformSweepFamily.allocate G p);intros K f P m ready0;rewrite answer_ren.
 eapply (install K A (ren f p) (ren f q) (rn f d) old (ren f s) (rn f u) (rn f an) (rn f bod) (rn f y) (rn f l) (rn f r) (rn f h) (rn f j) (rn f ll) (rn f rr) (rn f x) (rn f z) (rn f c) (rn f i) (rn f k) P laws);first [exact (lift _ _ _ _ _ _ _ _ _ _ m S)|exact ready0|pose proof (m _ D) as H;rewrite ArithmeticParallelPassViewSyntax.details_rename,binary_rename in H;exact H|pose proof (m _ V) as H;rewrite results_ren,binary_rename in H;exact H|pose proof (m _ C) as H;rewrite ArithmeticParallelPassViewSyntax.contracted_rename in H;exact H|pose proof (m _ F) as H;rewrite ArithmeticUniformLambdaView.parts_ren in H;exact H].
Qed.
Theorem apply_call G A p q d old s u an bod y l r h j (laws:rules A) (S:site G A p q d (Application old) s u)
 (D:derives G (details q AppNode (s 1) (s 2) (s 3) u (lam an bod) y)) (V:derives G (results A p d (Application old) s (lam an bod) y l r h j))
 (C:derives G (contracted q bod y u)):derives G (answer A p d (Application old) s u).
Proof.
 pose proof (and_left _ _ _ (and_left _ _ _ (and_left _ _ _ V))) as fn.
 eapply (ArithmeticUniformLambdaView.observe G p d (s 1) an bod l (s 6) h _ (and_left _ _ _ (supplied0 S)) fn).
 intros K f ll rr x z c i k m F;rewrite answer_ren.
 eapply (with_parts K A (ren f p) (ren f q) (rn f d) old (ren f s) (rn f u) (rn f an) (rn f bod) (rn f y) (rn f l) (rn f r) (rn f h) (rn f j) ll rr x z c i k laws);first [exact (lift _ _ _ _ _ _ _ _ _ _ m S)|exact F|pose proof (m _ D) as H;rewrite ArithmeticParallelPassViewSyntax.details_rename,binary_rename in H;exact H|pose proof (m _ V) as H;rewrite results_ren,binary_rename in H;exact H|pose proof (m _ C) as H;rewrite ArithmeticParallelPassViewSyntax.contracted_rename in H;exact H].
Qed.
End ArithmeticUniformSweepCall.
Print Assumptions ArithmeticUniformSweepCall.apply_call.
