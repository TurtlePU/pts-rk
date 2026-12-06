(** The fragment is exactly the bundled Hw checker for bounded H formulas. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool.
From Hw Require Syntax Theories.
From RankPrefix Require Bounded.
Module H:=Hw.Syntax.
Module T:=Hw.Theories.
Fixpoint object(t:H.term):Bounded.object:=match t with
|H.Var i=>Bounded.slot i|H.Fn1 0 u=>Bounded.level(object u)|_=>Bounded.slot 0 end.
Fixpoint drop(t:Bounded.object):Bounded.object:=match t with
|Bounded.slot i=>Bounded.slot(Nat.pred i)|Bounded.level u=>Bounded.level(drop u)end.
Fixpoint test(p:H.formula):Bounded.test:=match p with
|H.Eq a b=>Bounded.same(object a)(object b)
|H.Rel2 0 a b=>Bounded.member(object a)(object b)
|H.Not q=>Bounded.denies(test q)|H.Imp q r=>Bounded.implies(test q)(test r)
|H.All(H.Imp(H.Rel2 0(H.Var 0)t)q)=>Bounded.every(drop(object t))(test q)
|_=>Bounded.same(Bounded.slot 0)(Bounded.slot 0)end.
Lemma term_exact t:T.term_wf T.TH t=true->Bounded.term_of(object t)=t.
Proof. induction t as[i|i|[|i]t ih|i a b];cbn;intros;try discriminate;try reflexivity;unfold T.vh;f_equal;apply ih;assumption. Qed.
Lemma drop_exact t:T.term_wf T.TH t=true->H.occurs_term 0 t=false->Bounded.shift(drop(object t))=object t.
Proof. induction t as[[|i]|i|[|i]t ih|i a b];cbn;intros;try discriminate;try reflexivity;unfold T.vh;f_equal;apply ih;assumption. Qed.
Theorem parse p:T.delta0b T.TH p=true->Bounded.formula_of(test p)=p.
Proof.
 unfold T.delta0b;rewrite andb_true_iff;intros[wf code];apply T.boundedb_sound in code;revert wf.
 induction code;intro wf;cbn [test Bounded.formula_of].
 - apply andb_true_iff in wf as[wa wb];now rewrite !term_exact.
 - discriminate.
 - destruct r;try discriminate;cbn in wf;apply andb_true_iff in wf as[wa wb];cbn;now rewrite !term_exact.
 - discriminate.
 - now rewrite IHcode.
 - cbn in wf;apply andb_true_iff in wf as[wp wq];now rewrite IHcode1,IHcode2.
 - cbn in wf;apply andb_true_iff in wf as[wt wp];rewrite IHcode,drop_exact,term_exact;auto.
Qed.
Lemma language_term T' t (lang:T'=T.TH \/ T'=T.THFinite):T.term_wf T'(Bounded.term_of t)=true.
Proof. destruct lang as[->| ->];induction t;cbn;auto. Qed.
Lemma language T' p (lang:T'=T.TH \/ T'=T.THFinite):T.formula_wf T'(Bounded.formula_of p)=true.
Proof. induction p;cbn [Bounded.formula_of T.formula_wf T.mem];rewrite ?IHp,?IHp1,?IHp2,?language_term by assumption;
 destruct lang as[->| ->];reflexivity. Qed.
Lemma ax_checked T' a p(lang:T'=T.TH \/ T'=T.THFinite):
 T.axiom_formula T'(T.HSep (Bounded.term_of a)(Bounded.formula_of p))=
 Some(T.separation_formula(Bounded.term_of a)(Bounded.formula_of p)).
Proof.
 assert(g:T.formula_wf T'(T.separation_formula(Bounded.term_of a)(Bounded.formula_of p))=true).
 { unfold T.separation_formula,H.Ex,H.Iff,H.And,T.mem;cbn [T.formula_wf T.term_wf].
   rewrite !T.formula_wf_ren,!T.term_wf_ren,language_term,language by assumption.
   destruct lang as[->| ->];reflexivity. }
 destruct lang as[->| ->];unfold T.axiom_formula;cbn [T.raw_axiom T.is_h T.guard];rewrite g;reflexivity.
Qed.
Print Assumptions parse.
Print Assumptions ax_checked.
