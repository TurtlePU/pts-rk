(** Bounded arithmetic templates interpreted at expressions with model
    parameters. Induction uses the translated EA formula and its actual
    delta0b test. *)
From Stdlib Require Import Lists.List Setoid Morphisms.
From Hw Require Export EAAckermannBits EAAckermannSyntax.
From Pi1Limits Require Export FiniteCostPackAlgebra.
Import ListNotations.
Open Scope pack_scope.
Unset Implicit Arguments.

Inductive test :=
| equal (t u:term) | order (t u:term) | bit (i row:term)
| both (p q:test) | implies (p q:test) | equiv (p q:test)
| some (limit:term)(p:test) | every (limit:term)(p:test).
Fixpoint formula_of p:=match p with
| equal t u=>Eq t u | order t u=>le t u | bit i b=>eaa_member_formula i b
| both p q=>And(formula_of p)(formula_of q) | implies p q=>Imp(formula_of p)(formula_of q)
| equiv p q=>Iff(formula_of p)(formula_of q)
| some b p=>bounded_exists b(formula_of p) | every b p=>bounded_forall b(formula_of p) end.
Definition push {X:Type}(x:X)(xs:nat->X)i:=match i with O=>x|S j=>xs j end.
Definition member {M}(a b:@expr M):=exists x y,eval a x /\ eval b y /\ eaa_member M x y.

Fixpoint holds {M}(env:nat->@expr M) p : Prop :=
 let v:=interpret env in match p with
 | equal t u=>v t==v u | order t u=>v t<=v u | bit i b=>member(v i)(v b)
 | both p q=>holds env p /\ holds env q | implies p q=>holds env p -> holds env q
 | equiv p q=>holds env p <-> holds env q
 | some b p=>exists x,x<=v b /\ holds(push x env)p
 | every b p=>forall x,x<=v b -> holds(push x env)p end.

Section Sound.
Context {M:ea_rel_structure}(classic:forall P:Prop,~~P->P)(hm:er_model M).
Let A:=er_model_algebra M hm.
Lemma member_values a b x y (hx:eval a x)(hy:eval b y):
 member a b <-> eaa_member M x y.
Proof.
 split;[intros [u [v [hu [hv uv]]]];exact(proj1(eaa_member_proper M classic hm u x v y
    (unique hm a _ _ hu hx)(unique hm b _ _ hv hy))uv)|intro xy;exists x,y;auto].
Qed.
Lemma sound p : forall env rho,(forall i,eval(env i)(rho i)) ->
 (holds env p <-> er_formula_denote M rho(formula_of p)).
Proof.
 induction p as [t u|t u|t u|p ih q jh|p ih q jh|p ih q jh|b p ih|b p ih];
   intros env rho ok;cbn [holds formula_of].
 - destruct(er_term_total M A rho t)as [x hx],(er_term_total M A rho u)as [y hy].
   rewrite(values hm _ _ x y (proj2(interpretation hm _ _ ok _ x)hx)(proj2(interpretation hm _ _ ok _ y)hy)).
   symmetry;apply er_eq_values;assumption.
 - destruct(er_term_total M A rho t)as [x hx],(er_term_total M A rho u)as [y hy].
   rewrite(orders hm _ _ x y (proj2(interpretation hm _ _ ok _ x)hx)(proj2(interpretation hm _ _ ok _ y)hy)).
   symmetry;apply er_le_values;assumption.
 - destruct(er_term_total M A rho t)as [x hx],(er_term_total M A rho u)as [y hy].
   rewrite(member_values _ _ x y (proj2(interpretation hm _ _ ok _ x)hx)(proj2(interpretation hm _ _ ok _ y)hy)).
   symmetry;apply eaa_member_denote;assumption.
 - rewrite(er_and_denote M classic),(ih _ _ ok),(jh _ _ ok);reflexivity.
 - cbn [er_formula_denote];rewrite(ih _ _ ok),(jh _ _ ok);reflexivity.
 - rewrite(er_iff_denote M classic),(ih _ _ ok),(jh _ _ ok);reflexivity.
 - destruct(er_term_total M A rho b)as [v hb].
   pose proof(proj2(interpretation hm _ _ ok _ v)hb)as hv.
   rewrite(enc_bounded_exists_denote M classic A rho _ _ v hb);split.
   + intros [x [leq yes]];destruct(total hm x)as [u hu];exists u;split.
     * exact(proj1(orders hm _ _ u v hu hv)leq).
     * apply(proj1(ih (push x env)(er_extend M u rho)ltac:(intros [|i];[exact hu|apply ok]))),yes.
   + intros [u [leq yes]];exists(lit u);split.
     * exact(proj2(orders hm (lit u) _ u v (er_eq_refl M A u)hv)leq).
     * apply(proj2(ih (push(lit u)env)(er_extend M u rho)ltac:(intros [|i];[apply er_eq_refl,A|apply ok]))),yes.
 - destruct(er_term_total M A rho b)as [v hb].
   pose proof(proj2(interpretation hm _ _ ok _ v)hb)as hv.
   rewrite(enc_bounded_forall_denote M A rho _ _ v hb);split.
   + intros all u leq;apply(proj1(ih (push(lit u)env)(er_extend M u rho)
       ltac:(intros [|i];[apply er_eq_refl,A|apply ok]))),all.
     exact(proj2(orders hm (lit u) _ u v (er_eq_refl M A u)hv)leq).
   + intros all x leq;destruct(total hm x)as [u hu].
     apply(proj2(ih (push x env)(er_extend M u rho)ltac:(intros [|i];[exact hu|apply ok]))),all.
     exact(proj1(orders hm _ _ u v hu hv)leq).
Qed.

Theorem induction p xs (P:@expr M->Prop) (small:delta0b TEA(formula_of p)=true)
 (rep:forall x,holds(push x(environment xs))p <-> P x)
 (base:P 0)(step:forall x,P x->P(unary 0%nat x)):forall x,P x.
Proof.
 destruct(assignment hm xs)as [rho args].
 assert(read:forall x v, eval x v -> (P x <-> er_formula_denote M(er_extend M v rho)(formula_of p))).
 { intros x v hx;rewrite <-rep;apply sound;intros [|i];[exact hx|apply args]. }
 intro x;destruct(total hm x)as [v hx];apply(proj2(read _ _ hx)).
 apply(ean_formula_induction M classic hm _ small).
 - intros z hz;exact(proj1(read 0 _ hz)base).
 - intros i j suc ih.
   pose(hi:=er_eq_refl M A i:eval(lit i)i).
   assert(hj:eval(unary 0%nat(lit i))j)by(exists i;auto).
   exact(proj1(read _ _ hj)(step(lit i)(proj2(read _ _ hi)ih))).
Qed.
End Sound.
Print Assumptions induction.
