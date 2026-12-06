(** The Hw checker tests the resulting formula, so an unused instantiating
    term may be outside the language. Recover an equivalent legal input. *)
From Stdlib Require Import Bool.Bool.
From Hw Require Syntax Theories.
Module H:=Hw.Syntax.
Module T:=Hw.Theories.
Local Abbreviation legal t := (T.term_wf T.TH t=true).
Definition fill t := if T.term_wf T.TH t then t else H.Var 0.
Lemma filled t:legal(fill t).
Proof. unfold fill;destruct(T.term_wf T.TH t)eqn:ok;auto. Qed.
Lemma term t sigma tau (equal:forall i,legal(sigma i)->sigma i=tau i):
 legal(H.subst_term sigma t)->H.subst_term sigma t=H.subst_term tau t.
Proof.
 induction t as [i|c|f u ih|f u ih v jh];cbn;try discriminate;auto.
 destruct f;[|discriminate];intro ok;now rewrite ih.
Qed.
Lemma formula p : forall sigma tau, (forall i,legal(sigma i)->sigma i=tau i)->
 T.formula_wf T.TH (H.subst sigma p)=true -> H.subst sigma p=H.subst tau p.
Proof.
 induction p as [u v|i u|i u v|i u v z|p ip q iq|p ip|p ip];intros sigma tau equal ok;
 cbn [H.subst T.formula_wf T.rel1_ok T.rel2_ok T.rel3_ok] in *;try discriminate.
 - apply andb_true_iff in ok as [a b];f_equal;eapply term;eauto.
 - destruct i;[|discriminate]. apply andb_true_iff in ok as[a b];f_equal;eapply term;eauto.
 - apply andb_true_iff in ok as [a b];f_equal;eauto.
 - f_equal;eauto.
 - f_equal;apply ip;[|exact ok]. intros [|i] h;[reflexivity|].
   cbn [H.up_subst] in *;rewrite T.term_wf_ren in h;now rewrite equal.
Qed.
Lemma repair p t (ok:T.formula_wf T.TH(H.subst0 t p)=true):
 H.subst0 t p=H.subst0(fill t)p.
Proof.
 unfold H.subst0;apply formula;[|exact ok]. intros [|i] h;[|reflexivity].
 cbn [H.single] in *;unfold fill;now rewrite h.
Qed.
Lemma hterm t:T.term_wf T.THFinite t=T.term_wf T.TH t.
Proof. induction t;cbn;congruence. Qed.
Lemma hformula p:T.formula_wf T.THFinite p=T.formula_wf T.TH p.
Proof. induction p;cbn [T.formula_wf T.rel1_ok T.rel2_ok T.rel3_ok];rewrite ?hterm;congruence. Qed.
Print Assumptions repair.
