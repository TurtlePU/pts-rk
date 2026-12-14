(** The comparison needs simultaneous substitution only for the actual scoped
    body and argument of a contracted source. The left edge itself supplies
    their scopes in a common original checker. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticFormulaActions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticFusedZeroFrameWitnesses ArithmeticScopeViews ArithmeticParallelPassObservation ArithmeticParallelPassViewSyntax ArithmeticWorkerBodyParallelProgram ArithmeticSuperdevelopment ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticSuperdevelopmentSubstitutionCases ArithmeticSuperdevelopmentSubstitutionRules ArithmeticSuperdevelopmentSubstitutionScope ArithmeticSuperdevelopmentTriangleSyntax ArithmeticSuperdevelopmentTriangleInputs ArithmeticSuperdevelopmentTriangle ArithmeticSuperdevelopmentSquareAt.
Module ArithmeticSuperdevelopmentScopedTriangle.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticSuperdevelopmentSubstitutionCases.ArithmeticSuperdevelopmentSubstitutionCases ArithmeticSuperdevelopmentSubstitutionRules.ArithmeticSuperdevelopmentSubstitutionRules ArithmeticSuperdevelopmentTriangleSyntax.ArithmeticSuperdevelopmentTriangleSyntax.
Local Abbreviation move:=ArithmeticFusedZeroFrameWitnesses.move.
Local Abbreviation check:=ArithmeticCheckerFacts.model.
Definition sc (p:nat->term) n t:=fact (p 15) (Succ (p 14)) Scope [n;t].
Definition test_sc p n t u:=Imp (sc p n t) (claim p n t u).
Definition motive_sc:motive.
Proof. refine (Motive test_sc _ _ _ _).
 - intros;apply bounded_imp;[apply fact_bounded|apply (test_bounded triangle)].
 - intros p q n t u E;unfold test_sc,sc;rewrite (E 14),(E 15);f_equal;apply (test_ext triangle p q n t u E).
 - intros;unfold test_sc,sc;cbn [rename_formula];rewrite fact_rename,ArithmeticSuperdevelopmentTriangleInputs.claim_rename;reflexivity.
 - intros;unfold test_sc,sc;cbn [subst_formula];rewrite fact_subst;change claim with (test triangle);rewrite test_subst;reflexivity.
Defined.
Definition square (p:nat->term):=ArithmeticSuperdevelopmentSquareAt.law (p 4) (p 5) (p 2) (p 3) (p 15) (Succ (p 14)) (data_bound p).
Lemma square_rename p f:rename_formula f (square p)=square (ren f p).
Proof. unfold square;rewrite ArithmeticSuperdevelopmentSquareAt.law_rename;reflexivity. Qed.
Lemma square_ext p q (E:forall i,p i=q i):square p=square q.
Proof. unfold square,data_bound,ArithmeticParallelPassViewSyntax.radius,greedy;repeat rewrite E;reflexivity. Qed.
Record resources G (p:nat->term):Type:=Resources {
 size_eq:p 3=Succ (p 16);
 source:derives G (setup p);
 raw_model:derives G (check (p 16) (p 2) (Succ (p 16)));
 scope_model:derives G (check (p 14) (p 15) (Succ (p 14)));
 room:derives G (Le (ArithmeticSuperdevelopmentSubstitutionScope.limit (p 0) (p 16)) (p 14));
 substitution:derives G (square p)}.
Definition raise G K f (mv:move G K f) p q (E:forall i,q i=rename_term f (p i)) (R:resources G p):resources K q.
Proof.
 destruct R as [W M C N H S];constructor.
 - rewrite !E,W;reflexivity.
 - rewrite (setup_ext q (ren f p) E);pose proof (mv _ M) as A;rewrite setup_rename in A;exact A.
 - rewrite !E;pose proof (mv _ C) as A;rewrite model_rename in A;exact A.
 - rewrite !E;pose proof (mv _ N) as A;rewrite model_rename in A;exact A.
 - rewrite !E;pose proof (mv _ H) as A;cbn [rename_formula] in A;rewrite ArithmeticSuperdevelopmentSubstitutionScope.limit_rename in A;exact A.
 - rewrite (square_ext q (ren f p) E);pose proof (mv _ S) as A;rewrite square_rename in A;exact A.
Defined.
Definition under_fact G A p (R:resources G p):resources (A::G) p.
Proof. destruct R;constructor;first [assumption|apply under;assumption]. Defined.
Definition image G p n t u (R:resources G p) (F:derives G (observed p n t u)) (S:derives G (sc p n t)):derives G (sc p n u).
Proof. destruct R as [W M C N H Z];pose proof (and_left _ _ _ M) as D;unfold checked in D;rewrite W in D.
 eapply ArithmeticSuperdevelopmentSubstitutionScope.original_scope;[exact D|exact C|exact N|exact H|exact F|exact S]. Defined.
Definition parts G p k s (R:resources G p) (H:k<>Id) (S:derives G (sc p (s 0) (input k s))):
 derives G (And (sc p (s 0) (s 1)) (sc p (next (node k) (s 0)) (s 2))).
Proof. eapply ArithmeticScopeViews.node_children;[exact (scope_model _ _ R)|destruct k;[contradiction|exact S|exact S|exact S|exact S]]. Defined.
Definition children G p k s (R:resources G p) (S:derives G (sc p (s 0) (input k s))) (I:mapped G motive_sc k p s):mapped G triangle k p s.
Proof. destruct k;[exact tt| | | |]. all:destruct I as [F A];split;[eapply imp_elim;[exact F|eapply and_left]|eapply imp_elim;[exact A|eapply and_right]];
 first [eapply (parts _ _ Pi);[exact R|discriminate|exact S]|eapply (parts _ _ Lam);[exact R|discriminate|exact S]|eapply (parts _ _ App);[exact R|discriminate|exact S]|eapply (parts _ _ Beta);[exact R|discriminate|exact S]].
Defined.
Definition local_square G p k s (R:resources G p) (D:raw G k p s) (S:derives G (sc p (s 0) (input k s))):ArithmeticSuperdevelopmentTriangle.need G p k s.
Proof.
 destruct k;try exact tt. destruct D as [F [A _]].
 pose proof (parts G p Beta s R ltac:(discriminate) S) as P.
 pose proof (image G p _ _ _ R F (and_left _ _ _ P)) as LF.
 pose proof (image G p _ _ _ R A (and_right _ _ _ P)) as LA.
 eapply ArithmeticSuperdevelopmentSquareAt.from_scopes;[exact (substitution _ _ R)|apply and_intro;[|exact LA]].
 eapply and_right;exact (ArithmeticScopeViews.node_children G LamNode (p 14) (p 15) (s 0) (s 3) (s 4) (scope_model _ _ R) LF).
Defined.
Definition step_rule G p k s (R:resources G p) (B:ArithmeticSuperdevelopmentTriangleInputs.locals G k s (p 0))
 (O:derives G (observed p (s 0) (input k s) (output k s))) (D:raw G k p s) (I:mapped G motive_sc k p s):derives G (test_sc p (s 0) (input k s) (output k s)).
Proof.
 apply imp_intro.
 match goal with |-derives (?A::?J) _=>pose (K:=A::J);pose (RR:=under_fact G A p R);
 assert (BB:ArithmeticSuperdevelopmentTriangleInputs.locals K k s (p 0)) by (intros i j;apply under;apply B;exact j);
 assert (DD:raw K k p s) by (destruct k;try exact tt;destruct D as [F [Q U]];repeat split;first [apply under;assumption|exact tt]);
 assert (II:mapped K motive_sc k p s) by (destruct k;try exact tt;destruct I;split;apply under;assumption);
 eapply ArithmeticSuperdevelopmentTriangle.claim_rule;[exact (source _ _ RR)|exact (local_square K p k s RR DD (here G A))|exact BB|exact DD|exact (children K p k s RR (here G A) II)|apply under;exact O] end.
Defined.
Theorem triangle_edge G p n t u v (R:resources G p) (S:derives G (sc p n t)) (E:derives G (observed p n t u)) (O:derives G (ArithmeticParallelPassObservation.obs (greedy p) n t v)):
 derives G (ArithmeticWorkerBodyParallelProgram.pass (p 4) (p 5) n u v).
Proof. eapply use;[|exact O];eapply imp_elim;[|exact S].
 eapply (ArithmeticSuperdevelopmentSubstitutionRules.induction G motive_sc p);[eapply and_left;exact (source _ _ R)| |exact E].
 intros K f mv q e k s B F D I;eapply step_rule;[exact (raise G K f mv p q e R)|exact B|exact F|exact D|exact I].
Qed.
End ArithmeticSuperdevelopmentScopedTriangle.
Print Assumptions ArithmeticSuperdevelopmentScopedTriangle.triangle_edge.
