(** Remove the fresh witness from the predicate and both binders from the
    bounding term in Hw's original separation axiom. *)
From Hw Require Syntax Theories.
From TableHierarchy Require Import Check Language.
Module H := Hw.Syntax.

Lemma term_at t : forall f v u j l r,
 (forall i, v (f i)=u i) -> (forall next i,l next i=r next i) ->
 read_term (H.ren_term f t) j v l = read_term t j u r.
Proof.
 induction t as [i|c|g t ih|g s is t it]; intros f v u j l r eq cont;
 cbn [H.ren_term read_term]; try reflexivity.
 - now rewrite eq,cont.
 - destruct g;[|reflexivity]. apply ih;[exact eq|].
   intros next i;now rewrite cont.
Qed.

Lemma formula_at p : forall f v u j, (forall i, v(f i)=u i) ->
 interpret (H.ren f p) j v=interpret p j u.
Proof.
 induction p as [s t|i s|i s t|i s t z|p ip q iq|p ip|p ip]; intros f v u j eq;
 cbn [H.ren interpret];try reflexivity.
 - apply term_at;[exact eq|intros;apply term_at;auto].
 - destruct i;[|reflexivity]. apply term_at;[exact eq|intros;apply term_at;auto].
 - now rewrite ip with (u:=u), iq with (u:=u).
 - now rewrite ip with (u:=u).
 - f_equal;apply ip;intros [|i];cbn [push H.up_ren];auto.
Qed.

Definition base a f env := read_term a (S(S f)) env (fun _ z=>mem (S f) z).
Definition test p f env := interpret p (S(S f)) (push (S f) env).
Definition wanted a p f env := conjH (base a f env)(test p f env).
Definition match_column l r := conjH (arr l r)(arr r l).
Definition body a p f env := match_column (mem(S f)f) (wanted a p f env).
Definition original a p f env := no (every f (no (every (S f) (body a p f env)))).

Theorem literal a p f env :
 interpret (Theories.separation_formula a p) f env = original a p f env.
Proof.
 unfold Theories.separation_formula,H.Ex,H.Iff,H.And,Theories.mem.
 cbn [interpret read_term]. unfold original,body,match_column,wanted,base,test,conjH,no.
 rewrite (term_at a (fun i=>S(S i)) (push(S f)(push f env)) env
   (S(S f)) _ (fun _ z=>mem(S f)z)) by reflexivity.
 rewrite (formula_at p (H.up_ren S) (push(S f)(push f env)) (push(S f)env) (S(S f)))
   by (intros [|i];reflexivity).
 reflexivity.
Qed.
Print Assumptions literal.
