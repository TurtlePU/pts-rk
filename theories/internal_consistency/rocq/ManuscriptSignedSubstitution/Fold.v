(** Object-EA induction on physical signed witnesses in the six-rule table. *)
From Stdlib Require Import List Lia.
From ManuscriptProbeDepth Require DepthCalls DepthView.
From ManuscriptArithmeticEquations Require EquationProgram EquationRows.
From ManuscriptArithmeticTyping Require TypingProgram TypingViews.
From ManuscriptObservationCost Require Import RowInduction.
From PTSrk.SelfConsistency Require Import ArithmeticArgumentPruning ArithmeticDomainSyntax.
From PTSrk.SelfConsistency Require Import ArithmeticArgumentPruning ArithmeticPairDeductions ArithmeticCallBounds
 ArithmeticLeastModelSubstitution ArithmeticHornModelSubstitution.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticEquality.ArithmeticEquality.
Local Abbreviation rn:=rename_term.
Definition opcode_of (b:bool):=if b then Tree else Context.
Definition globals (z:env):=TypingProgram.model(z 0)(z 3)(Succ(z 2))(z 1).
Definition output i (x:env):query:=(EquationProgram.operation i,EquationProgram.fields i x).
Definition head G z q:=derives G(fact(z 1)(Succ(z 0))(fst q)(snd q)).
Definition children G z i:=TypingViews.premises G(z 1)(Succ(z 0))(EquationProgram.child i Var).
Definition external G z i:=TypingViews.premises G(z 3)(Succ(z 2))(EquationProgram.syntax i Var).
Definition kind (q:query):=match fst q with Tree=>true|_=>false end.
Definition key (q:query):=nth 1 (snd q) Zero.
Definition value (T:bool->formula) z (q:query):=subst_formula(with_fields(snd q)z)(T(kind q)).
Fixpoint values G T z qs:Type:=match qs with []=>unit|q::tail=>(derives G(value T z q)*values G T z tail)%type end.
Definition cases A T:=forall i G z, derives G(subst_formula z A)->
 (forall j,j<EquationRows.arity i->derives G(Le(Var j)(z 0)))->children G z i->external G z i->
 head G z(output i Var)->values G T z (EquationProgram.child i Var)->derives G(value T z(output i Var)).
Definition law A:=And(globals Var) A.
Lemma setup_at A z:subst_formula z(law A)=And(globals z)(subst_formula z A).
Proof. unfold law,globals,TypingProgram.model;cbn [subst_formula];rewrite ArithmeticLeastModelSubstitution.least_subst,ArithmeticHornModelSubstitution.relative_operator_subst;reflexivity. Qed.
Definition task T t (z:env) d fs:=Imp(fact(z 1)(Succ(z 0))(opcode_of t)fs)
 (Imp(Eq(nth 1 fs Zero)d)(subst_formula(with_fields fs z)(T t))).
Definition schema T t:=task T t (fun i=>Var(5+i))(Var 4)(RowInduction.args 4 Var).
Lemma task_at T t z d v:BoundedWalk.instance 4(schema T)t z d v=task T t z d(RowInduction.args 4 v).
Proof. unfold BoundedWalk.instance,schema,task;cbn [subst_formula];rewrite fact_subst,RowInduction.fields_sub.
 unfold RowInduction.args;cbn [seq map nth join subst_term BoundedWalk.bind Nat.ltb Nat.leb Nat.sub Nat.add].
 repeat f_equal;try apply ArithmeticFormulaSubstitution.subst_formula_ext;intro i;do 5(try destruct i as [|i];try reflexivity);reflexivity. Qed.
Lemma small T (bt:forall tag,bounded(T tag)):forall t,bounded(schema T t).
Proof. intro;apply bounded_imp;[apply fact_bounded|apply bounded_imp;[constructor|apply ArithmeticFiniteSetActions.substitution_bounded,bt]]. Qed.
Definition prior T:=BoundedWalk.past(BoundedWalk.both 4(schema T)).
Lemma invoke_prior G T z d (q:query)(I:derives G(prior T z d))
 (len:length(snd q)=4)(shape:fst q=opcode_of(kind q))(lt:derives G(Le(Succ(key q))d))
 (r:derives G(fact(z 1)(Succ(z 0))(fst q)(snd q))):derives G(value T z q).
Proof. set(v:=fun i=>nth i(snd q)Zero).
 assert(b:forall i,i<4->derives G(Le(v i)(z 0))) by (intros;apply ArithmeticDiscreteOrder.reflects;exact(field_bound _ _ _ _ _ i r)).
 pose proof(BoundedWalk.child _ _ _ (kind q) _ d (key q) v I lt b) as D;rewrite task_at in D;unfold v in D;rewrite RowInduction.reargs in D by exact len.
 unfold task in D;rewrite <-shape in D;exact(imp_elim _ _ _ (imp_elim _ _ _ D r)(eq_reflexivity _ _)).
Qed.
Lemma smaller G i z T d (I:derives G(prior T z d))(E:derives G(Eq(key(output i Var))d))
 (C:children G z i): values G T z (EquationProgram.child i Var).
Proof. destruct i;cbn [EquationProgram.child values];try exact tt.
 all:repeat match goal with |-prod _ _=>split end;try exact tt.
 all:eapply invoke_prior;[exact I|reflexivity|reflexivity|eapply right_equality;[exact E|]|first[exact(C 0 _ _ eq_refl)|exact(C 1 _ _ eq_refl)]].
 all:first[apply DepthCalls.bin_left|apply DepthCalls.bin_right|apply ArithmeticPairDeductions.right_bound].
Qed.
Definition selection(b:bool):=if b then DepthView.Signed else DepthView.Step.
Lemma classify b i (I:In i(DepthView.groups(selection b))):match i with DepthView.Equation k=>kind(output k Var)=b|_=>False end.
Proof. destruct b;cbn[selection DepthView.groups In map]in I;repeat destruct I as [<-|I];try contradiction;reflexivity. Qed.
Lemma advance A T (branch:cases A T) G z d t (M:derives G(subst_formula z(law A)))(I:derives G(prior T z d)):
 derives G(BoundedWalk.instance 4(schema T)t z d Var).
Proof. rewrite setup_at in M;rewrite task_at;apply imp_intro,imp_intro;set(fs:=RowInduction.args 4 Var).
 match goal with |-derives (?e::?p::?g) _=>pose(H:=under _ e _ (here g p));pose(E:=here (p::g)e) end.
 match goal with |-derives ?J _=>change (derives J (subst_formula(with_fields fs z)(T t))) end.
 assert(R:derives _ (fact(z 1)(Succ(z 0))(DepthView.opcode_of(selection t))fs))by(destruct t;exact H).
 eapply(DepthView.inspect _ (z 0)(z 3)(Succ(z 2))(z 1)(selection t) fs _ ltac:(do 2 apply under;exact(and_left _ _ _ M)) R).
 intros node inc J f mv regs eq cs ext guard;pose proof(classify _ _ inc)as ot;destruct node as [| | | | |i];try contradiction.
 rewrite fields_ren.
 assert(fields:ArithmeticFactTransport.fields J (snd(output i Var))(map(rn f)fs)).
 { apply Views.aligned;[rewrite length_map;destruct i;reflexivity|intro n;rewrite ArithmeticArgumentPruning.nth_rename;apply eq]. }
 pose(out:=output i Var).
 change(kind out=t)in ot.
 assert(op:fst out=opcode_of t) by (rewrite <-ot;destruct i;reflexivity).
 apply(Views.field_transport _ _ _ fields [] (T t) (CostProgram.act f z)).
 change (derives J(subst_formula(with_fields(snd out)(CostProgram.act f z))(T t)));rewrite <-ot.
 apply(branch i J (CostProgram.act f z)).
 - pose proof(mv _ (under _ _ _ (under _ _ _ (and_right _ _ _ M)))) as r;rewrite ArithmeticFormulaActions.rename_subst_formula in r;exact r.
 - exact regs.
 - exact cs.
 - exact ext.
 - change (derives J(fact(rn f(z 1))(Succ(rn f(z 0)))(fst out)(snd out)));rewrite op.
   eapply(ArithmeticFactTransport.transport _ _ _ _ (map(rn f)fs));[|pose proof(mv _ H) as h;rewrite fact_rename in h;exact h].
   apply Views.aligned;[rewrite length_map;destruct i;reflexivity|intro n;rewrite ArithmeticArgumentPruning.nth_rename;apply symmetry,eq].
 - eapply smaller;[| |exact cs].
   + pose proof(mv _ (under _ _ _ (under _ _ _ I))) as p;unfold prior in p;rewrite BoundedWalk.past_ren in p;exact p.
   + eapply ArithmeticEquality.transitivity;[exact(eq 1)|exact(mv _ E)].
Qed.
Theorem run G z t fs T A (bt:forall tag,bounded(T tag))(branch:cases A T)
 (len:length fs=4)(M:derives G(globals z))(H:derives G(subst_formula z A))
 (P:derives G(fact(z 1)(Succ(z 0))(opcode_of t)fs)):
 derives G(subst_formula(with_fields fs z)(T t)).
Proof. assert(L:derives G(subst_formula z(law A))) by (rewrite setup_at;apply and_intro;assumption).
 pose proof(BoundedWalk.all 4 (schema T)(law A)(small T bt)(advance A T branch) G z L) as a.
 pose proof(all_elim _ _ (nth 1 fs Zero) a) as F;rewrite prop_inst in F;set(v:=fun i=>nth i fs Zero).
 assert(B:forall i,i<4->derives G(Le(v i)(z 0))) by (intros;apply ArithmeticDiscreteOrder.reflects;exact(field_bound _ _ _ _ _ i P)).
 pose proof(BoundedWalk.read G 4 (schema T) t z (nth 1 fs Zero) v F B) as r;rewrite task_at in r;unfold v in r;rewrite RowInduction.reargs in r by exact len.
 exact(imp_elim _ _ _ (imp_elim _ _ _ r P)(eq_reflexivity _ _)).
Qed.
Print Assumptions run.
