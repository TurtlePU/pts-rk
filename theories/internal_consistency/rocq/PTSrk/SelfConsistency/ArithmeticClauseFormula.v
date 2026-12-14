(** Literal arithmetic formulas for one finite schematic program. Local
    variables are existentially bound; calls can only cite earlier table rows. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ArithmeticTraceSyntax
 ArithmeticHornProofs ArithmeticTableDigits.
Import ListNotations.
Module ArithmeticClauseFormula.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ArithmeticTraceSyntax.ArithmeticTraceSyntax
 ArithmeticHornProofs.ArithmeticHornProofs ArithmeticTableDigits.ArithmeticTableDigits.
Fixpoint term_bound t:=match t with
 |Var i=>S i|Zero=>0|Succ t|Exp t=>term_bound t
 |Add s t|Mul s t=>Nat.max(term_bound s)(term_bound t)end.
Lemma term_agreement t v u:
 (forall i,i<term_bound t->v i=u i)->term_value v t=term_value u t.
Proof.
 induction t;intro H;cbn [term_value];cbn [term_bound] in H;f_equal;auto;
 first[apply IHt1|apply IHt2];intros i Hi;apply H;lia.
Qed.
Definition constraint_bound g:=match g with Equal s t|LessEq s t=>Nat.max(term_bound s)(term_bound t)end.
Definition local_count c:=Nat.max(term_bound(head c))
 (Nat.max(fold_right Nat.max 0(map term_bound(premises c)))
 (fold_right Nat.max 0(map constraint_bound(guards c)))).
Lemma maximum_member A(f:A->nat)xs x:In x xs->f x<=fold_right Nat.max 0(map f xs).
Proof. induction xs;cbn [In map fold_right];[tauto|intros[<-|H];[lia|specialize(IHxs H);lia]]. Qed.
Lemma clause_agreement c v u:
 (forall i,i<local_count c->v i=u i)->
 term_value v(head c)=term_value u(head c) /\
 (Forall(satisfies v)(guards c)<->Forall(satisfies u)(guards c)) /\
 (forall t,In t(premises c)->term_value v t=term_value u t).
Proof.
 intro H;split;[apply term_agreement;intros i Hi;apply H;unfold local_count;lia|];split.
 - assert(HG:forall g,In g(guards c)->(satisfies v g<->satisfies u g)).
   { intros g Hg;pose proof(maximum_member _ constraint_bound(guards c)g Hg)as HB.
     destruct g;unfold satisfies,constraint_formula;cbn [functional holds];
     rewrite (term_agreement t v u),(term_agreement t0 v u);try tauto;
     intros i Hi;apply H;unfold local_count;cbn [constraint_bound] in HB;lia. }
   rewrite !Forall_forall;split;intros HV g Hg;[apply HG|apply HG];auto.
 - intros t HT;apply term_agreement;intros i Hi;apply H.
   pose proof(maximum_member _ term_bound(premises c)t HT);unfold local_count;lia.
Qed.
Fixpoint extend_list xs v:=match xs with []=>v|x::xs=>extend x(extend_list xs v)end.
Lemma extend_list_after xs v i:extend_list xs v(length xs+i)=v i.
Proof. induction xs;cbn [length Nat.add extend_list extend];auto. Qed.
Lemma extend_list_before xs v i:i<length xs->extend_list xs v i=nth i xs 0.
Proof. revert i;induction xs;intros[|i]Hi;cbn [length] in Hi;try lia;cbn [extend_list extend nth];auto;apply IHxs;lia. Qed.
Lemma finite_environment n v e:
 exists xs,length xs=n /\ forall i,i<n->extend_list xs e i=v i.
Proof.
 exists(map v(seq 0 n));split;[rewrite length_map,length_seq;reflexivity|].
 intros i Hi;rewrite extend_list_before by(rewrite length_map,length_seq;exact Hi).
 rewrite (nth_indep _ _ (v 0)) by(rewrite length_map,length_seq;exact Hi).
 rewrite map_nth with(d:=0);rewrite seq_nth by exact Hi;reflexivity.
Qed.
Fixpoint exists_n n A:=match n with 0=>A|S n=>exists_n n(TEx A)end.
Lemma exists_n_exact n:forall A e,holds e(functional(exists_n n A))<->
 exists xs,length xs=n /\ holds(extend_list xs e)(functional A).
Proof.
 induction n;intros A e;cbn [exists_n].
 - split;[intro H;exists[];auto|intros[xs[HL H]];apply length_zero_iff_nil in HL;subst;exact H].
 - rewrite IHn;split.
   + intros[xs[HL[x H]]];exists(x::xs);split;cbn [length extend_list];auto.
   + intros[[|x xs][HL H]];[discriminate|];exists xs;split;[cbn [length] in HL;lia|exists x;exact H].
Qed.
Definition up n:=rename_term(fun i=>n+i).
Lemma up_value n t xs e:length xs=n->term_value(extend_list xs e)(up n t)=term_value e t.
Proof. intro HL;unfold up;rewrite rename_term_value;apply term_ext;intro i;rewrite <-HL;apply extend_list_after. Qed.
Fixpoint conjunction xs:=match xs with []=>TEq Zero Zero|x::xs=>TAnd x(conjunction xs)end.
Lemma conjunction_exact xs e:holds e(functional(conjunction xs))<->Forall(fun A=>holds e(functional A))xs.
Proof.
 induction xs;cbn [conjunction functional holds term_value].
 - split;intro H;constructor.
 - split;[intros[HA HX];constructor;[exact HA|apply IHxs;exact HX]|
   intro H;inversion H;subst;split;[assumption|apply IHxs;assumption]].
Qed.
Definition earlier T b i t:=TEx(TAnd(TLe(Succ(Var 0))(shift_term i))
 (digit_formula(shift_term T)(shift_term b)(Var 0)(shift_term t))).
Lemma earlier_exact T b i t e:holds e(functional(earlier T b i t))<->
 exists j,j<term_value e i /\ digit(term_value e T)(term_value e b)j=term_value e t.
Proof.
 unfold earlier;cbn [functional holds];split;intros[j[HJ HD]];exists j;
 rewrite digit_formula_exact,digit_relation_exact in *;cbn [term_value extend] in *;
 rewrite !shift_term_value in *;split;assumption.
Qed.
Definition clause_body c T b i:=
 TAnd(digit_formula T b i(head c))
 (TAnd(conjunction(map constraint_formula(guards c)))
 (conjunction(map(earlier T b i)(premises c)))).
Definition clause_formula c T b i:=exists_n(local_count c)
 (clause_body c(up(local_count c)T)(up(local_count c)b)(up(local_count c)i)).
Lemma body_exact c T b i e:holds e(functional(clause_body c T b i))<->
 digit(term_value e T)(term_value e b)(term_value e i)=term_value e(head c) /\
 Forall(satisfies e)(guards c) /\
 Forall(fun t=>exists j,j<term_value e i /\ digit(term_value e T)(term_value e b)j=term_value e t)(premises c).
Proof.
 unfold clause_body;cbn [functional holds];rewrite digit_formula_exact,digit_relation_exact,!conjunction_exact.
 rewrite !Forall_map;unfold satisfies;split;intros[HH[HG HP]];repeat split;try assumption.
 all: eapply Forall_impl;[|exact HP];intros t HT;apply earlier_exact;exact HT.
Qed.
Theorem clause_formula_exact c T b i e:holds e(functional(clause_formula c T b i))<->
 exists v,term_value v(head c)=digit(term_value e T)(term_value e b)(term_value e i) /\
 Forall(satisfies v)(guards c) /\
 Forall(fun t=>exists j,j<term_value e i /\ digit(term_value e T)(term_value e b)j=term_value v t)(premises c).
Proof.
 unfold clause_formula;rewrite exists_n_exact;split.
 - intros[xs[HL H]];apply body_exact in H;rewrite !up_value in H by exact HL.
   exists(extend_list xs e);destruct H as[HH[HG HP]];repeat split;try assumption;congruence.
 - intros[v[HH[HG HP]]];destruct(finite_environment(local_count c)v e)as[xs[HL HE]].
   exists xs;split;[exact HL|];apply body_exact;rewrite !up_value by exact HL.
   destruct(clause_agreement c(extend_list xs e)v HE)as[EH[EG EP]].
   split;[rewrite EH;congruence|];split;[apply EG;exact HG|].
   apply Forall_forall;intros t HT;rewrite EP by exact HT.
   apply Forall_forall with(x:=t)in HP;assumption.
Qed.
Fixpoint program_formula P T b i:=match P with
 |[]=>TFalse|c::P=>TOr(clause_formula c T b i)(program_formula P T b i)end.
Theorem program_formula_exact P T b i e:holds e(functional(program_formula P T b i))<->
 step P(fun y=>exists j,j<term_value e i /\ digit(term_value e T)(term_value e b)j=y)
 (digit(term_value e T)(term_value e b)(term_value e i)).
Proof.
 induction P;cbn [program_formula functional holds];unfold step in *.
 - split;[contradiction|intros[c[v[H _]]];contradiction].
 - rewrite clause_formula_exact,IHP;split.
   + intros[[v[HH[HG HP]]]|[c[v[HC HR]]]];[exists a,v;repeat split;try assumption;left;reflexivity|
       exists c,v;split;[right;exact HC|exact HR]].
   + intros[c[v[[<-|HC][HH[HG HP]]]]];[left;exists v;auto|right;exists c,v;auto].
Qed.
End ArithmeticClauseFormula.
Print Assumptions ArithmeticClauseFormula.clause_formula_exact.
Print Assumptions ArithmeticClauseFormula.program_formula_exact.
