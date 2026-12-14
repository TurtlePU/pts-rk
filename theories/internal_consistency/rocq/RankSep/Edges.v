(** Pay the rank and raw-bit queries once from the ambient complete level. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Robinson Require Import FiniteFold.
From Uniform Require Import Language.
From UniformTarget Require Cut.
From GenRule Require Rule.
From UniformTest Require Order.
From ClosedCut Require Stopped Carrier.
From Algebraic Require Selection.
From ModelChoice Require Virtual Moves.
From HierarchyTest Require Graphs Language.
From RankCut Require Arithmetic Names Objects.
From RankExt Require Endpoint Gate Bridge.
From RankSep Require Import Logic Interval Dyadic.
Import FirstOrder FunctionalSyntax ListNotations.
Local Abbreviation use x y:=(implication_elim _ _ _ _ x y).
Local Abbreviation lhs x:=(conjunction_left _ _ _ _ x).
Local Abbreviation rhs x:=(conjunction_right _ _ _ _ x).
Definition ticket {n}(c:term n):=conjunction(Gate.test c)(calc c).
Lemma ticket_sub {n m}(f:Fin n->term m)c:fsubst f(ticket c)=ticket(tsubst f c).
Proof. unfold ticket;cbn [fsubst];now rewrite Gate.test_sub,calc_sub. Qed.
Definition window:Virtual.condition.
Proof. refine {|Virtual.test:=@ticket;Virtual.test_sub:=@ticket_sub|}.
 intros;rewrite <-(Rule.variable_formulas _ _ r _ (fun j=>@eq_refl _ (variable(r j)))),ticket_sub,
 (Rule.variable_terms r _ (fun _=>eq_refl));reflexivity. Defined.
Definition good {n} G (c:term n)(t:derives G(ticket c)):derives G(Uniform.Selector.good c):=
 Virtual.old_good _ _ _ (Carrier.underlying Selection.law _ _ (lhs(lhs t))).
Lemma observe {n} G (c i r a h:term n)(tab:derives G(Gate.test c))(hf:derives G(less_equal h c))
 (x:derives G(Arithmetic.name i r))(y:derives G(Arithmetic.name a h))(edge:derives G(Graphs.member i r a h)):
 derives G(conjunction(less_equal i c)(Graphs.bit i a)).
Proof. pose(gc:=Virtual.old_good _ _ _ (Carrier.underlying Selection.law _ _ (lhs tab))).
 pose(rf:=Cut.below_twice G c h r gc hf (lhs(lhs edge))).
 pose(idx:=Cut.below_twice G c r i gc rf(Endpoint.band_bound _ _ _ x)).
 exact(conjunction_intro _ _ _ _ idx(Bridge.emit _ _ _ _ _ x edge
 (rhs(Bridge.at_index _ i a h c(Gate.accounted_at _ _ _ _ tab y hf)idx)))). Qed.
Lemma publish {n} G(c i r a h:term n)(tab:derives G(Gate.test c))(hf:derives G(less_equal h c))
 (inc:derives G(less_equal i c))(x:derives G(Arithmetic.name i r))(y:derives G(Arithmetic.name a h))
 (bit:derives G(Graphs.bit i a)):derives G(Graphs.member i r a h).
Proof. apply conjunction_intro;[|apply disjunction_right;exact bit].
 pose(loc:=use(lhs(Bridge.at_index _ i a h c(Gate.accounted_at _ _ _ _ tab y hf)inc))bit).
 eapply existential_elim;[exact loc|].
 match goal with |-derives (?M::?J)_=>pose(D:=M::J);pose(w:=here_rule J M)end.
 pose(l:=@trename n (S n) fsucc).
 assert(old:derives D(Arithmetic.name(l i)(l r))).
 { apply under.
   pose proof(Moves.proof _ _ x _ fsucc _ (fun F H=>in_map _ _ _ H))as X.
   rewrite <-(Rule.variable_formulas _ _ fsucc _ (fun j=>@eq_refl _ (variable(fsucc j)))),Arithmetic.name_sub in X;
   repeat rewrite (Rule.variable_terms fsucc _ (fun _=>eq_refl))in X;exact X. }
 pose(eq:=Names.unique D (l i)(variable fzero)(l r)(lhs w)old).
 pose(F:=Order.member (@variable (S(S n)) fzero)(trename fsucc(l h))).
 assert(inst:forall t,instantiate F t=Order.member t(l h))by(intro;unfold instantiate,F;rewrite Arithmetic.lt_sub,instance_shift_term;reflexivity).
 change(derives D(Order.member(l r)(l h)));rewrite <-(inst(l r));eapply equality_replace;[exact eq|rewrite inst;exact(rhs w)].
Qed.
Lemma inherit_name {n} G(a h p k:term n)(old:derives G(Arithmetic.name a h))(coord:derives G(Arithmetic.coordinate p k))
 (ph:derives G(less_equal p h))(kh:derives G(less_equal k h)):derives G(Arithmetic.name p k).
Proof. apply conjunction_intro;[exact coord|]. eapply existential_elim;[exact(rhs old)|].
 match goal with |-derives (?M::?J)_=>pose(D:=M::J);pose(ts:=here_rule J M)end.
 pose(l:=@trename n (S n) fsucc).
 pose(F:=fun n (x r:term n)=>existential(Arithmetic.fits(variable fzero)(trename fsucc x)(trename fsucc r))).
 assert(ren:frename fsucc(F n p k)=F(S n)(l p)(l k)).
 { rewrite <-(Rule.variable_formulas _ _ fsucc _ (fun j=>@eq_refl _ (variable(fsucc j))));unfold F;
   cbn [fsubst];rewrite Arithmetic.fits_sub,!Uniform.Language.lift_tm;
   repeat rewrite(Rule.variable_terms fsucc _ (fun _=>eq_refl));reflexivity. }
 change(derives D(frename fsucc(F n p k)));rewrite ren;apply(existential_intro _ _ _ (variable fzero));unfold instantiate;
 rewrite Arithmetic.fits_sub,!instance_shift_term.
 pose(gc:=Virtual.old_good _ _ _ (Carrier.underlying Selection.law _ _ (lhs(lhs ts)))).
 apply conjunction_intro;[exact(lhs ts)|];apply conjunction_intro;eapply Cut.below_twice;[exact gc|exact(rhs(rhs ts))| |exact gc|exact(rhs(rhs ts))|];
 apply under;[exact(Moves.proof _ _ ph _ fsucc _ (fun F H=>in_map _ _ _ H))|exact(Moves.proof _ _ kh _ fsucc _ (fun F H=>in_map _ _ _ H))].
Qed.
Definition fiber {n}(p h:term n):=existential(conjunction(less_equal(variable fzero)(trename fsucc h))
 (Arithmetic.coordinate(trename fsucc p)(variable fzero))).
Lemma partition {n} G (c p h:term n)(tab:derives G(ticket c))(pf:derives G(less_equal p c))(hf:derives G(less_equal h c))
 (band:derives G(Graphs.band h h))(ph:derives G(less_equal p h)):derives G(fiber p h).
Proof. pose(e:=four c p h p h).
 refine(use(use(call Stopped.law G e [0;1] fibers_row(rhs(rhs(rhs(current G e(rhs tab))))) _)band)ph);sizes. Qed.
Print Assumptions publish.
Print Assumptions partition.
