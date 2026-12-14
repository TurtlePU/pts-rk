(** Strengthen an occurrence invariant with the actual binary transition
    and its fixed pair of graphs. Its unary source-origin test is preserved. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticPositiveSyntax ArithmeticLeastModelSubstitution ArithmeticRelativeHornSyntax ArithmeticStampCopyProgram ArithmeticRankedOccurrenceInduction ArithmeticUniformStampObservers ArithmeticUniformSweepWitness ArithmeticUniformSweepSite ArithmeticLiftedPassProgram ArithmeticLiftedPassConstructors ArithmeticLiftedPassStorage ArithmeticLiftedPassSupply ArithmeticLiftedPassRows ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticLiftedPassInvariant.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation fs:=(nat->term).
Local Abbreviation rn:=rename_term.
Local Abbreviation st:=subst_term.
Local Abbreviation test:=ArithmeticRankedOccurrenceInduction.test.
Local Abbreviation origin:=ArithmeticUniformSweepWitness.origin.
Local Abbreviation edge:=ArithmeticUniformSweepWitness.edge.
Local Abbreviation allowed:=ArithmeticUniformSweepSite.allowed.
Local Abbreviation graph:=ArithmeticLiftedPassRows.edge.
Local Abbreviation ready:=ArithmeticLiftedPassStorage.ready.
Local Abbreviation box:=ArithmeticLiftedPassStorage.fields.
Local Abbreviation one:=(Succ Zero).
Local Abbreviation two:=(Succ one).
Definition tail k (p:fs) i:=p(k+i).
Lemma graph_ren p n t l u a f:rename_formula f (graph p n t l u a)=graph (ren f p) (rn f n) (rn f t) (rn f l) (rn f u) (rn f a).
Proof. unfold graph,ArithmeticLiftedPassConstructors.seen,box;rewrite ArithmeticLiftedPassProgram.fact_ren,ArithmeticLiftedPassStorage.size_ren;reflexivity. Qed.
Lemma graph_sub p n t l u a f:subst_formula f (graph p n t l u a)=graph (sub f p) (st f n) (st f t) (st f l) (st f u) (st f a).
Proof. unfold graph,ArithmeticLiftedPassConstructors.seen,box;rewrite ArithmeticLiftedPassProgram.fact_sub,ArithmeticLiftedPassSupply.size_sub;reflexivity. Qed.
Lemma graph_ext p q n t l u a (E:forall i,p i=q i):graph p n t l u a=graph q n t l u a.
Proof. unfold graph,ArithmeticLiftedPassConstructors.seen,box,ArithmeticLiftedPassStorage.size,ArithmeticLiftedPassStorage.bound,ArithmeticUniformStampObservers.rank_size;repeat rewrite E;reflexivity. Qed.
Lemma ready_ext p q u v (E:forall i,p i=q i) (F:forall i,u i=v i):ready p u=ready q v.
Proof. unfold ready,ArithmeticLiftedPassConstructors.tables,box,ArithmeticLiftedPassStorage.size,ArithmeticLiftedPassStorage.bound,ArithmeticUniformStampObservers.rank_size;repeat rewrite E;repeat rewrite F;reflexivity. Qed.
Lemma ready_bounded p q:bounded (ready p q).
Proof. unfold ready;apply bounded_and;[apply bounded_eq|apply bounded_and;[apply bounded_eq|apply bounded_and]].
 - unfold ArithmeticStampCopyProgram.model;apply ArithmeticLeastModelSubstitution.least_bounded,ArithmeticRelativeHornSyntax.operator_bounded.
 - unfold ArithmeticLiftedPassConstructors.tables,ArithmeticLiftedPassProgram.model,ArithmeticLiftedPassProgram.relation;apply ArithmeticLeastModelSubstitution.least_bounded;constructor;apply ArithmeticRelativeHornSyntax.operator_bounded. Qed.
Definition action A (p:fs) d n t l g h:=And (test A p d n t l g h) (And (Imp (Eq d one) (graph (tail 3 p) n (p 0) (p 1) t l)) (Imp (Eq d two) (ready (tail 8 p) p))).
Definition decorate A:=ArithmeticRankedOccurrenceInduction.Motive (action A)
 (fun p d n t l g h=>ltac:(apply bounded_and;[apply ArithmeticRankedOccurrenceInduction.test_bounded|apply bounded_and;apply bounded_imp;first [apply bounded_eq|apply ArithmeticCheckerFacts.fact_bounded|apply ready_bounded]]))
 (fun p q d n t l g h E=>ltac:(unfold action;f_equal;[apply ArithmeticRankedOccurrenceInduction.test_ext;exact E|f_equal;[f_equal;rewrite (E 0),(E 1);apply graph_ext;intro i;exact (E(3+i))|f_equal;apply ready_ext;[intro i;exact (E(8+i))|exact E]]]))
 (fun p d n t l g h f=>ltac:(unfold action;cbn [rename_formula];rewrite ArithmeticRankedOccurrenceInduction.test_rename,graph_ren,ArithmeticLiftedPassStorage.ready_ren;reflexivity))
 (fun p d n t l g h f=>ltac:(unfold action;cbn [subst_formula];rewrite ArithmeticRankedOccurrenceInduction.test_subst,graph_sub,ArithmeticLiftedPassSupply.ready_sub;reflexivity)).
Definition impossible G a X (E:derives G (Eq Zero (Succ a))):derives G X.
Proof. apply false_elim;eapply imp_elim;[apply arithmetic,successor_nonzero|apply symmetry;exact E]. Defined.
Definition next_impossible G X (E:derives G (Eq one two)):derives G X.
Proof. eapply (impossible G Zero);eapply imp_elim;[apply arithmetic,successor_injective|exact E]. Defined.
Definition origin_in G A p n t l g h (O:derives G (origin A p n t l g h)):derives G (origin (decorate A) p n t l g h).
Proof. apply and_intro;[exact O|apply and_intro;apply imp_intro;eapply impossible;apply here]. Defined.
Definition trace_in G A p n t l g h u a b (O:derives G (edge A p n t l g h u a b)) (E:derives G (graph p n t l u a)):derives G (edge (decorate A) p n t l g h u a b).
Proof. apply and_intro;[exact O|apply and_intro;[apply imp_intro,under;exact E|apply imp_intro,next_impossible,here]]. Defined.
Definition trace_out G A p n t l g h u a b (V:derives G (edge (decorate A) p n t l g h u a b)):derives G (graph p n t l u a).
Proof. eapply imp_elim;[eapply and_left;eapply and_right;exact V|apply eq_reflexivity]. Defined.
Definition permit G A p q (E:derives G (allowed A p q)) (R:derives G (ready p q)):derives G (allowed (decorate A) p q).
Proof. apply and_intro;[exact E|apply and_intro;[apply imp_intro;eapply next_impossible;apply symmetry,here|apply imp_intro,under;exact R]]. Defined.
Definition graphs G A p q (P:derives G (allowed (decorate A) p q)):derives G (ready p q).
Proof. eapply imp_elim;[do 2 eapply and_right;exact P|apply eq_reflexivity]. Defined.
End ArithmeticLiftedPassInvariant.
Print Assumptions ArithmeticLiftedPassInvariant.trace_out.
Print Assumptions ArithmeticLiftedPassInvariant.graphs.
