(** Bounded quantifiers in the original matrix can be read in the ambient
    diagram or in a fixed margin. Only the free variables of the matrix
    have to lie in the margin. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lia.
From Hw Require Import Syntax Theories HSetoidSemantics HInterpretation RelationalInterpretation
 FullNATInterpretation HFiniteMarginSemantics.
From Pi1Limits Require RelativeDomain RelativeHLogic RelativeR RelativeRecovery.
Unset Implicit Arguments.
Module L:=RelativeHLogic. Module D:=RelativeDomain.
Definition matrix q:=hfm_matrix(full_nat_interpretation 0)q.
Section Structure.
Variable B:Prop.
Variable M:h_setoid_structure.
Variable hm:RelativeRecovery.laws B M.
Local Abbreviation r:=(RelativeRecovery.interpret B M).
Local Abbreviation in_margin:=(D.margin B M).
Definition below x y:=RelativeR.J B(L.member B M x y \/ L.eqv B M x y).
Lemma order n t u v:r v(full_nat_translation n(Rel2 0 t u)) <->below(hs_term_denote M v t)(hs_term_denote M v u).
Proof. apply L.alternative. Qed.
Lemma order_down n x y:in_margin n y->below x y->in_margin n x.
Proof.
 intros old step;apply L.stable;intro deny;apply step;intros edge;apply deny,(D.lower B M hm n y x old edge).
Qed.
Lemma scope_margin n x v:r(hs_extend M x v)(h_nat_minus_template n)<->in_margin n x.
Proof. exact(D.current B M (h_nat_minus_template n)(h_nat_minus_template_scoped n) (hs_extend M x v)). Qed.
Theorem absolute p (bd:bounded p):forall n k v,formula_wf TPred p=true->scoped k p=true->
 (forall i,i<k->in_margin n(v i))->(r v(full_nat_translation n p)<->r v(matrix p)).
Proof.
 induction bd;intros n k v wf sc fit;try reflexivity.
 - cbn [formula_wf] in wf;cbn [scoped] in sc.
   change ((r v(full_nat_translation n p)->B)<->(r v(matrix p)->B));now rewrite(IHbd n k v wf sc fit).
 - cbn in wf,sc;apply andb_true_iff in wf as [wp wq];apply andb_true_iff in sc as [sp sq].
   change ((r v(full_nat_translation n p)->r v(full_nat_translation n q))<->(r v(matrix p)->r v(matrix q))).
   now rewrite(IHbd1 n k v wp sp fit),(IHbd2 n k v wq sq fit).
 - cbn [formula_wf] in wf;repeat rewrite andb_true_iff in wf.
   destruct wf as [[[_ _] ht] wp];destruct(predicate_term_is_variable t ht)as [j ->];destruct j as [|j];[discriminate|].
   cbn [scoped scoped_term] in sc;repeat rewrite andb_true_iff in sc;destruct sc as [[_ sj] sp].
   apply Nat.ltb_lt in sj.
   set(env:=fun x=>hs_extend M x v).
   change ((forall x,r(env x)(h_nat_minus_template n)->r(env x)(full_nat_translation n(Rel2 0(Var 0)(Var(S j))))->
     r(env x)(full_nat_translation n p)) <->
     (forall x,r(env x)(full_nat_translation n(Rel2 0(Var 0)(Var(S j))))->r(env x)(matrix p))).
   assert(extended:forall x,in_margin n x->forall i,i<S k->in_margin n(env x i)).
   { intros x hx [|i] le;[exact hx|apply fit;lia]. }
   split.
   + intros all x le;assert(hx:in_margin n x).
     { apply(order_down n x(v j));[apply fit;lia|exact(proj1(order n _ _ _)le)]. }
     apply(proj1(IHbd n (S k)(env x)wp sp(extended x hx))),all;[apply scope_margin,hx|exact le].
   + intros all x hx le;apply scope_margin in hx.
     apply(proj2(IHbd n (S k)(env x)wp sp(extended x hx))),all,le.
Qed.
End Structure.
Print Assumptions absolute.
