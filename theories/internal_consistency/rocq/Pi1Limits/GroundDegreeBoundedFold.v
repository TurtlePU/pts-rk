(** Install the explicit programs for zero, successor, sum and product as
    the four original arguments of the Good induction. *)
From Stdlib Require Import Arith.PeanoNat Lists.List Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks DefEq AbstractRewriting.
From Interpretation_of_R Require Import DirectRKernel DirectRStructural DirectRLogic.
From Interpretation_of_R.functional Require Import DirectRCodes DirectRFoundations DirectRFunctionalBounded
 DirectRFunctionalCases.
From Pi1Limits Require Import GroundDegreeObservation GroundDegreeBoundedRealizer GroundDegreeSplit
 GroundDegreeBoundedBranches GroundDegreeBoundedEnumeration GroundDegreeBoundedPack.
Import ListNotations Codes DirectRKernel.Core Structural NegativeLogic FunctionalCases.
Unset Implicit Arguments.
Local Abbreviation named := GroundDegreeBoundedEnumeration.named.

Definition launch {k} n (x:Term nat k):=app(lift_closed(FunctionalBounded.invariant_motive n))x.
Lemma moved {k} n(x:Term nat k):shift(launch n x)=launch n(shift x).
Proof. unfold launch,shift;rewrite rename_application,rename_lift_closed;reflexivity. Qed.
Lemma launch_typed {k}(G:Ctx nat k)n x:Typed G x(lift_closed Domain)->Typed G(launch n x)(𝓤 10).
Proof. intro tx;exact(family_application _ _ _ (motive_in_context G n)tx). Qed.
Lemma start {k}(G:Ctx nat k)n x p:Typed G x(lift_closed Domain)->Typed G p(launch n x)->Typed G p(InvariantAt n x).
Proof. intros tx hi;exact(tConv hi (FunctionalBounded.invariant_formation G n _ tx)(FunctionalBounded.invariant_motive_beta n x)). Qed.
Lemma finish_case {k}(G:Ctx nat k)n x p:Typed G x(lift_closed Domain)->Typed G p(InvariantAt n x)->Typed G p(launch n x).
Proof. intros tx hi;apply(tConv hi(launch_typed _ n _ tx));symmetry;apply FunctionalBounded.invariant_motive_beta. Qed.

Definition ready {k}(G:Ctx nat k)(env:nat->Term nat k)n x j:=
 Typed G(env x)(lift_closed Domain) /\ Typed G(env j)(InvariantAt n(env x)).
Lemma move_ready {k}(G:Ctx nat k)env n x j h A:x<>h->j<>h->ready G env n x j->
 ready(G & A)(under h env)n x j.
Proof. intros nx nj [tx hi];unfold ready;rewrite(after env h x nx),(after env h j nj),
 lift_closed_shift,<-FunctionalBounded.shift_invariant;split;now apply weakening. Qed.
Lemma entered {k}(G:Ctx nat k)env n x j:x<>j->Typed G(env x)(lift_closed Domain)->
 ready(G & launch n(env x))(under j env)n x j.
Proof. intros ne tx;unfold ready;rewrite(after env j x ne).
 assert(ty:Typed(G & launch n(env x))(shift(env x))(lift_closed Domain))by(rewrite lift_closed_shift;now apply weakening).
 split;[exact ty|apply start;[exact ty|]];rewrite <-moved;unfold under;rewrite Nat.eqb_refl;exact(tV _ fzero). Qed.
Definition first_body n:=let x:=named 0 2 in let y:=unary x in
 wrap n(term_of y)(receive_inv n(name 0)(name 1)(name 6)2 3
  (spine [observed y;one n](name 7))).
Lemma first_body_typed {k}(G:Ctx nat k)env n:ready G env n 0 1->
 Typed G(scoped env(first_body n))(InvariantAt n(scoped env(term_of(unary(named 0 2))))).
Proof.
 intros R;unfold first_body;apply wrap_typed;[free|free|exact(FunctionalBounded.successor_formation _ _ (proj1 R))|].
 intros X K J eta stock.
 pose proof(move_ready _ _ n 0 1 7 K ltac:(lia) ltac:(lia)
 (move_ready _ _ n 0 1 6 (𝓤 8) ltac:(lia) ltac:(lia) R))as R1.
 apply(receive_typed J eta n (name 0)(name 1)(name 6)2 3 _);[free|exact(proj1 R1)|exact(proj2 R1)|exact(proj1 stock)|].
 intros X' A B;set(theta:=under 3(under 2 eta)).
 pose proof(received J eta n 0 2 3 ltac:(lia) ltac:(lia) ltac:(lia) (proj1 R1))as src.
 change(Typed(J & A & B)(scoped theta(spine[observed(unary(named 0 2));one n](name 7)))(theta 6)).
 apply(deliver _ theta n (unary(named 0 2)));[apply unary_known;exact(proj1 src)| |apply one_typed,src].
 apply(move_pipes _ _ _ _ 3 B);try free;try lia.
 apply(move_pipes _ _ _ _ 2 A);try free;try lia;exact stock.
Qed.
Definition second_body n b:=let x:=named 0 4 in let y:=named 1 8 in let z:=binary b x y in
 wrap n(term_of z)(receive_inv n(name 0)(name 2)(name 6)4 5
 (receive_inv n(name 1)(name 3)(name 6)8 9(spine[observed z;two n b](name 7)))).
Lemma second_body_typed {k}(G:Ctx nat k)env n b:ready G env n 0 2->ready G env n 1 3->
 Typed G(scoped env(second_body n b))(InvariantAt n(scoped env(term_of(binary b(named 0 4)(named 1 8))))).
Proof.
 intros rx ry;unfold second_body;apply wrap_typed;[free|free| |].
 { destruct b;[exact(DirectRFunctionalMultiplication.FunctionalMultiplication.multiplication_formation _ _ _ (proj1 rx)(proj1 ry))|
 exact(DirectRFunctionalAddition.FunctionalAddition.addition_formation _ _ _ (proj1 rx)(proj1 ry))]. }
 intros Z K J eta stock.
 pose proof(move_ready _ _ n 0 2 7 K ltac:(lia) ltac:(lia)
 (move_ready _ _ n 0 2 6 (𝓤 8) ltac:(lia) ltac:(lia) rx))as X.
 pose proof(move_ready _ _ n 1 3 7 K ltac:(lia) ltac:(lia)
 (move_ready _ _ n 1 3 6 (𝓤 8) ltac:(lia) ltac:(lia) ry))as Y.
 apply(receive_typed J eta n (name 0)(name 2)(name 6)4 5 _);[free|exact(proj1 X)|exact(proj2 X)|exact(proj1 stock)|].
 intros x A B;set(theta:=under 5(under 4 eta)).
 pose proof(received J eta n 0 4 5 ltac:(lia) ltac:(lia) ltac:(lia)(proj1 X))as src.
 pose proof(move_ready _ _ n 1 3 5 B ltac:(lia) ltac:(lia)
 (move_ready _ _ n 1 3 4 A ltac:(lia) ltac:(lia) Y))as Y'.
 assert(stock':pipes(J & A & B)theta n(term_of(binary b(named 0 4)(named 1 8)))).
 { apply(move_pipes _ _ _ _ 5 B);try free;try lia;apply(move_pipes _ _ _ _ 4 A);try free;try lia;exact stock. }
 apply(receive_typed (J & A & B) theta n (name 1)(name 3)(name 6)8 9 _);[free|exact(proj1 Y')|exact(proj2 Y')|exact(proj1 stock')|].
 intros y C D;set(phi:=under 9(under 8 theta)).
 pose proof(received _ theta n 1 8 9 ltac:(lia) ltac:(lia) ltac:(lia)(proj1 Y'))as dst.
 pose proof(child _ _ n 0 4 5 9 D ltac:(lia)ltac:(lia)ltac:(lia)
 (child _ _ n 0 4 5 8 C ltac:(lia)ltac:(lia)ltac:(lia)src))as src'.
 apply(deliver _ phi n(binary b(named 0 4)(named 1 8)));[apply binary_known;[exact(proj1 src')|exact(proj1 dst)]| |now apply two_typed].
 apply(move_pipes _ _ _ _ 9 D);try free;try lia;apply(move_pipes _ _ _ _ 8 C);try free;try lia;exact stock'.
Qed.
Theorem zero {k}(G:Ctx nat k)env n:Typed G(scoped env(initial n))(launch n(lift_closed Codes.zero)).
Proof. apply finish_case;[apply lift_closed_typed,Foundations.zero_typed|].
 change(Typed G(scoped env(wrap n(num 0)(spine[obs 0;initial_cases n](name 7))))(InvariantAt n(lift_closed Codes.zero))).
 apply(wrap_typed G env n (num 0));[free|free|apply lift_closed_typed,Foundations.zero_typed|].
 intros x K J eta stock;apply(deliver J eta n(numerical 0));[apply num_known|exact stock|apply initial_typed].
Qed.
Print Assumptions first_body_typed.
Print Assumptions second_body_typed.

Lemma object_var {k}(G:Ctx nat k):Typed(G & lift_closed Domain)V0(lift_closed Domain).
Proof. rewrite lift_closed_shift;exact(tV _ fzero). Qed.
Definition bin {k} b (x y:Term nat k):=app(app(lift_closed(if b:bool then multiplication else addition))x)y.
Lemma bin_shift {k} b(x y:Term nat k):shift(bin b x y)=bin b(shift x)(shift y).
Proof. unfold bin,shift;rewrite !rename_application,rename_lift_closed;reflexivity. Qed.
Lemma succ_shift {k}(x:Term nat k):shift(FunctionalBounded.successor_at x)=FunctionalBounded.successor_at(shift x).
Proof. apply FunctionalBounded.shift_successor. Qed.
Lemma bin_typed {k}(G:Ctx nat k)b x y:Typed G x(lift_closed Domain)->Typed G y(lift_closed Domain)->
 Typed G(bin b x y)(lift_closed Domain).
Proof. destruct b;[apply DirectRFunctionalMultiplication.FunctionalMultiplication.multiplication_formation|
 apply DirectRFunctionalAddition.FunctionalAddition.addition_formation]. Qed.
Theorem successor_field {k}(G:Ctx nat k)env n:Typed G(scoped env(step n))(step_type(lift_closed(FunctionalBounded.invariant_motive n))).
Proof.
 unfold step_type;rewrite <-lift_closed_shift;apply(tLam(lift_closed_typed G _ _ Foundations.domain_formation)).
 apply(tLam (launch_typed _ n V0(object_var G))).
 change(Typed (G & lift_closed Domain & launch n V0)
   (scoped(under 1(under 0 env))(first_body n))(shift(launch n(FunctionalBounded.successor_at V0)))).
 rewrite moved,succ_shift.
 pose proof(entered _ (under 0 env)n 0 1 ltac:(lia)(object_var G))as r.
 apply finish_case;[apply FunctionalBounded.successor_formation;exact(proj1 r)|exact(first_body_typed _ _ n r)].
Qed.
Theorem binary_field {k}(G:Ctx nat k)env n b:Typed G(scoped env(combine n b))
 (binary_type(if b then multiplication else addition)(lift_closed(FunctionalBounded.invariant_motive n))).
Proof.
 unfold binary_type;rewrite <-!lift_closed_shift;apply(tLam(lift_closed_typed G _ _ Foundations.domain_formation)).
 apply(tLam(lift_closed_typed _ _ _ Foundations.domain_formation)).
 set(J:=G & lift_closed Domain & lift_closed Domain).
 set(eta:=under 1(under 0 env)).
 assert(tx:Typed J(eta 0)(lift_closed Domain)).
 { change(Typed J(shift V0)(lift_closed Domain));rewrite lift_closed_shift;apply weakening,object_var. }
 assert(ty:Typed J(eta 1)(lift_closed Domain))by exact(object_var(G & lift_closed Domain)).
 set(A:=launch n(eta 0));set(B:=launch n(eta 1)).
 change(Typed J(lam A(lam(launch n(under 2 eta 1))(scoped(under 3(under 2 eta))(second_body n b))))
 (Arrow A(Arrow B(launch n(bin b(eta 0)(eta 1)))))).
 apply(tLam(launch_typed _ n _ tx));rewrite shift_arrow.
 assert(bmove:shift B=launch n(under 2 eta 1))by apply moved.
 rewrite bmove.
 assert(ty':Typed(J & A)(under 2 eta 1)(lift_closed Domain))by(rewrite after,lift_closed_shift;[now apply weakening|lia]).
 apply(tLam(launch_typed _ n _ ty'));rewrite !moved,!bin_shift.
 pose proof(entered J eta n 0 2 ltac:(lia)tx)as r.
 pose proof(entered (J & A)(under 2 eta)n 1 3 ltac:(lia)ty')as s.
 pose proof(move_ready _ _ n 0 2 3 (launch n(under 2 eta 1)) ltac:(lia)ltac:(lia)r)as r'.
 apply finish_case;[apply bin_typed;[exact(proj1 r')|exact(proj1 s)]|exact(second_body_typed _ _ n b r' s)].
Qed.
Print Assumptions successor_field.
Print Assumptions binary_field.
