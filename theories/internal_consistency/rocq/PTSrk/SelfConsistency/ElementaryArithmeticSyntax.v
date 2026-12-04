(** Independent first-order arithmetic syntax. No PTS judgment occurs here.
    De Bruijn variables make substitutions capture-avoiding. Predicate-only
    bounded formulas have variable bounds by construction. *)
From Stdlib Require Import Arith.PeanoNat Lists.List Lia.

Module ElementaryArithmeticSyntax.
Inductive term:=Var:nat->term|Zero:term|Succ:term->term|
 Add:term->term->term|Mul:term->term->term|Exp:term->term.
Fixpoint rename_term(f:nat->nat)(t:term):term:=match t with
 |Var i=>Var(f i)|Zero=>Zero|Succ t=>Succ(rename_term f t)
 |Add s t=>Add(rename_term f s)(rename_term f t)
 |Mul s t=>Mul(rename_term f s)(rename_term f t)|Exp t=>Exp(rename_term f t)end.
Definition shift_term:=rename_term S.
Definition lift_subst(f:nat->term)i:=match i with 0=>Var 0|S i=>shift_term(f i)end.
Fixpoint subst_term(f:nat->term)(t:term):term:=match t with
 |Var i=>f i|Zero=>Zero|Succ t=>Succ(subst_term f t)
 |Add s t=>Add(subst_term f s)(subst_term f t)
 |Mul s t=>Mul(subst_term f s)(subst_term f t)|Exp t=>Exp(subst_term f t)end.
Inductive formula:=Eq:term->term->formula|Le:term->term->formula|
 Bot:formula|Imp:formula->formula->formula|And:formula->formula->formula|
 Or:formula->formula->formula|All:formula->formula|Ex:formula->formula.
Definition lift_rename(f:nat->nat)i:=match i with 0=>0|S i=>S(f i)end.
Fixpoint rename_formula f A:=match A with
 |Eq s t=>Eq(rename_term f s)(rename_term f t)
 |Le s t=>Le(rename_term f s)(rename_term f t)|Bot=>Bot
 |Imp A B=>Imp(rename_formula f A)(rename_formula f B)
 |And A B=>And(rename_formula f A)(rename_formula f B)
 |Or A B=>Or(rename_formula f A)(rename_formula f B)
 |All A=>All(rename_formula(lift_rename f)A)
 |Ex A=>Ex(rename_formula(lift_rename f)A)end.
Definition shift_formula:=rename_formula S.
Fixpoint subst_formula f A:=match A with
 |Eq s t=>Eq(subst_term f s)(subst_term f t)
 |Le s t=>Le(subst_term f s)(subst_term f t)|Bot=>Bot
 |Imp A B=>Imp(subst_formula f A)(subst_formula f B)
 |And A B=>And(subst_formula f A)(subst_formula f B)
 |Or A B=>Or(subst_formula f A)(subst_formula f B)
 |All A=>All(subst_formula(lift_subst f)A)
 |Ex A=>Ex(subst_formula(lift_subst f)A)end.
Definition replace_zero t i:=match i with 0=>t|S i=>Var i end.
Definition inst t A:=subst_formula(replace_zero t)A.
Definition Not A:=Imp A Bot.
Definition Iff A B:=And(Imp A B)(Imp B A).
Definition BAll t A:=All(Imp(Le(Var 0)(shift_term t))A).
Definition BEx t A:=Ex(And(Le(Var 0)(shift_term t))A).
Inductive bounded:formula->Prop:=
 |bounded_eq s t:bounded(Eq s t)|bounded_le s t:bounded(Le s t)|bounded_bot:bounded Bot
 |bounded_imp A B:bounded A->bounded B->bounded(Imp A B)
 |bounded_and A B:bounded A->bounded B->bounded(And A B)
 |bounded_or A B:bounded A->bounded B->bounded(Or A B)
 |bounded_all t A:bounded A->bounded(BAll t A)
 |bounded_ex t A:bounded A->bounded(BEx t A).

Definition extend(x:nat)(v:nat->nat)i:=match i with 0=>x|S i=>v i end.
Fixpoint term_value(v:nat->nat)t:=match t with
 |Var i=>v i|Zero=>0|Succ t=>S(term_value v t)
 |Add s t=>term_value v s+term_value v t|Mul s t=>term_value v s*term_value v t
 |Exp t=>2^(term_value v t)end.
Fixpoint holds(v:nat->nat)A:Prop:=match A with
 |Eq s t=>term_value v s=term_value v t|Le s t=>term_value v s<=term_value v t|Bot=>False
 |Imp A B=>holds v A->holds v B|And A B=>holds v A/\holds v B|Or A B=>holds v A\/holds v B
 |All A=>forall x,holds(extend x v)A|Ex A=>exists x,holds(extend x v)A end.
Lemma term_ext t:forall v w,(forall i,v i=w i)->term_value v t=term_value w t.
Proof. induction t;intros;cbn [term_value];f_equal;auto. Qed.
Lemma holds_ext A:forall v w,(forall i,v i=w i)->(holds v A<->holds w A).
Proof.
 induction A;intros v w H;cbn [holds];try(rewrite(term_ext _ v w H),(term_ext _ v w H);tauto);
 try tauto;try(first[rewrite IHA1,IHA2 by exact H;tauto]).
 - split;intros HA x;[apply(IHA(extend x v)(extend x w))|apply(IHA(extend x w)(extend x v))];
    try(intros[|i];cbn [extend];auto);auto.
 - split;intros[x HA];exists x;
    [apply(IHA(extend x v)(extend x w))|apply(IHA(extend x w)(extend x v))];
    try(intros[|i];cbn [extend];auto);auto.
Qed.
Lemma rename_term_value t:forall f v,term_value v(rename_term f t)=term_value(fun i=>v(f i))t.
Proof. induction t;intros;cbn [rename_term term_value];f_equal;auto. Qed.
Lemma rename_formula_value A:forall f v,holds v(rename_formula f A)<->holds(fun i=>v(f i))A.
Proof.
 induction A;intros f v;cbn [rename_formula holds];rewrite ?rename_term_value;try tauto.
 - rewrite IHA1,IHA2;tauto.
 - rewrite IHA1,IHA2;tauto.
 - rewrite IHA1,IHA2;tauto.
 - split;intros HA x.
   + apply(holds_ext A(fun i=>extend x v(lift_rename f i))(extend x(fun i=>v(f i))));
     [intros[|i];reflexivity|apply IHA,HA].
   + apply IHA;apply(holds_ext A(extend x(fun i=>v(f i)))(fun i=>extend x v(lift_rename f i)));
     [intros[|i];reflexivity|apply HA].
 - split;intros[x HA];exists x.
   + apply(holds_ext A(fun i=>extend x v(lift_rename f i))(extend x(fun i=>v(f i))));
     [intros[|i];reflexivity|apply IHA,HA].
   + apply IHA;apply(holds_ext A(extend x(fun i=>v(f i)))(fun i=>extend x v(lift_rename f i)));
     [intros[|i];reflexivity|exact HA].
Qed.
Lemma shift_term_value t v x:term_value(extend x v)(shift_term t)=term_value v t.
Proof. unfold shift_term;rewrite rename_term_value;reflexivity. Qed.
Lemma shift_formula_value A v x:holds(extend x v)(shift_formula A)<->holds v A.
Proof. unfold shift_formula;rewrite rename_formula_value;reflexivity. Qed.
Lemma subst_term_value t:forall f v,term_value v(subst_term f t)=term_value(fun i=>term_value v(f i))t.
Proof. induction t;intros;cbn [subst_term term_value];f_equal;auto. Qed.
Lemma lifted_value f v x i:
 term_value(extend x v)(lift_subst f i)=extend x(fun i=>term_value v(f i))i.
Proof. destruct i;cbn [lift_subst term_value extend];[reflexivity|apply shift_term_value]. Qed.
Lemma subst_formula_value A:forall f v,holds v(subst_formula f A)<->holds(fun i=>term_value v(f i))A.
Proof.
 induction A;intros f v;cbn [subst_formula holds];rewrite ?subst_term_value;try tauto.
 - rewrite IHA1,IHA2;tauto.
 - rewrite IHA1,IHA2;tauto.
 - rewrite IHA1,IHA2;tauto.
 - split;intros HA x.
   + apply(holds_ext A (fun i=>term_value(extend x v)(lift_subst f i))
       (extend x(fun i=>term_value v(f i)))) ;[apply lifted_value|apply IHA,HA].
   + apply IHA;apply(holds_ext A (extend x(fun i=>term_value v(f i)))
       (fun i=>term_value(extend x v)(lift_subst f i)));[intro i;symmetry;apply lifted_value|apply HA].
 - split;intros[x HA];exists x.
   + apply(holds_ext A (fun i=>term_value(extend x v)(lift_subst f i))
       (extend x(fun i=>term_value v(f i))));[apply lifted_value|apply IHA,HA].
   + apply IHA;apply(holds_ext A (extend x(fun i=>term_value v(f i)))
       (fun i=>term_value(extend x v)(lift_subst f i)));[intro i;symmetry;apply lifted_value|exact HA].
Qed.
Lemma inst_value t A v:holds v(inst t A)<->holds(extend(term_value v t)v)A.
Proof.
 unfold inst;rewrite subst_formula_value;apply holds_ext;intros[|i];reflexivity.
Qed.

Inductive predicate:=PEq:nat->nat->predicate|PLe:nat->nat->predicate|PZero:nat->predicate|
 PSucc:nat->nat->predicate|PAdd:nat->nat->nat->predicate|
 PMul:nat->nat->nat->predicate|PExp:nat->nat->predicate.
Definition embed_atom a:=match a with
 |PEq x y=>Eq(Var x)(Var y)|PLe x y=>Le(Var x)(Var y)|PZero x=>Eq(Var x)Zero
 |PSucc x y=>Eq(Succ(Var x))(Var y)|PAdd x y z=>Eq(Add(Var x)(Var y))(Var z)
 |PMul x y z=>Eq(Mul(Var x)(Var y))(Var z)|PExp x y=>Eq(Exp(Var x))(Var y)end.
Inductive pformula:=Atom:predicate->pformula|PBot:pformula|
 PImp:pformula->pformula->pformula|PAnd:pformula->pformula->pformula|
 POr:pformula->pformula->pformula|PAll:nat->pformula->pformula|PEx:nat->pformula->pformula.
Fixpoint embed A:=match A with
 |Atom a=>embed_atom a|PBot=>Bot|PImp A B=>Imp(embed A)(embed B)
 |PAnd A B=>And(embed A)(embed B)|POr A B=>Or(embed A)(embed B)
 |PAll x A=>BAll(Var x)(embed A)|PEx x A=>BEx(Var x)(embed A)end.
Theorem predicate_bounded A:bounded(embed A).
Proof. induction A;cbn [embed];try(constructor;assumption);destruct p;constructor. Qed.
End ElementaryArithmeticSyntax.
Print Assumptions ElementaryArithmeticSyntax.subst_formula_value.
Print Assumptions ElementaryArithmeticSyntax.predicate_bounded.
