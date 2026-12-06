(** Four rules for one bounded quantifier. A variable cutoff changes the
    number of primitive branches but leaves the rank ceiling fixed. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Robinson Require FiniteFold.
From Pi1Limits Require GroundEmitRules GroundDegreeCases.
From Pi1Limits Require Import GroundProofRanks GroundProofSubstitution GroundProofCases GroundProofOrder GroundProofAtoms GroundProofLogic.
Import FirstOrder FunctionalSyntax ListNotations.
Unset Implicit Arguments.
Local Abbreviation level := GroundDegreeCases.level.
Definition family := forall m,term m->formula m.
Definition stable (F:family) := forall m (x:term m),instantiate(F(S m)(variable fzero))x=F m x.
Definition range (b:forall m,term m) (m:nat) := less_equal (variable fzero)(trename fsucc(b m)).
Definition all_at b (F:family) m := universal(implication(range b m)(F(S m)(variable fzero))).
Definition some_at b (F:family) m := existential(conjunction(range b m)(F(S m)(variable fzero))).
Definition open_range {m} (b:forall m,term m)(x:term m) : instantiate(range b m)x=less_equal x(b m).
Proof. unfold instantiate,range;cbn[fsubst tsubst fin_match]; now rewrite FiniteFold.instance_shift_term. Qed.
Lemma reindex {n G} (t x y:term n) k (eqv:ticket k G(equal x y))(le:ticket k G(less_equal t x)):
 ticket k G(less_equal t y).
Proof. eapply(transport (less_equal(trename fsucc t)(variable fzero))(less_equal t) _ x y k eqv),le.
 Unshelve. intro s;unfold instantiate;cbn [fsubst tsubst fin_match];now rewrite FiniteFold.instance_shift_term. Defined.

Section Binders.
Variables (b:forall m,term m) (F:family)(N l k:nat).
Hypotheses (stable_F:stable F)(same_b:forall m,trename fsucc(b m)=b(S m))
 (rank:forall m x,level(F m x)=l)(room:Nat.max 16 (l+5)<=k)
 (eval_b:forall m (G:list(formula m)),ticket k G(equal(b m)(numeral N))).
Lemma rank_all m : level(all_at b F m)<=k.
Proof. change(Nat.max 4(Nat.max 13 (Nat.max 7(level(F(S m)(variable fzero)))))<=k). rewrite rank;lia. Qed.
Lemma rank_some m : level(some_at b F m)+1<=k.
Proof. change (S(Nat.max 4 (Nat.max 13 (Nat.max (S(S(Nat.max 7(Nat.max(S(level(F(S m)(variable fzero))))1))))1)))+1<=k).
 rewrite rank;lia. Qed.
Lemma number_below {m G} i (small:i<=N):ticket k G (less_equal(@numeral m i)(b m)).
Proof.
 apply(reindex _ (numeral N) _ k);[apply sym;[lia|apply eval_b]|].
 apply(lift (k:=13));[lia|apply below_numeral,small]. Defined.
Lemma range_num m G (held:ticket k G(range b m)) : ticket k G(less_equal(variable fzero)(numeral N)).
Proof. apply(reindex _ (b(S m)) _ k);[apply eval_b|]. unfold range in held;now rewrite same_b in held. Defined.

Theorem all_yes m G (every:forall i,i<=N->forall j C,ticket k C(F j(numeral i))) : ticket k G(all_at b F m).
Proof.
 assert (inner:ticket k (map(frename fsucc)G) (implication(range b m)(F(S m)(variable fzero)))).
 { apply imp_intro;[change(Nat.max 7(level(F(S m)(variable fzero)))<=k);rewrite rank;lia|].
   apply (below _ _ (variable fzero) N k ltac:(lia));[rewrite rank;lia|apply range_num,assume;[now left|change(6<=k);lia]|].
   intros i small. eapply(transport (F _ (variable fzero)) (F _) (stable_F _) (numeral i) (variable fzero) k).
   - apply sym;[lia|apply assume;[now left|change(6<=k);lia]].
   - apply every,small. }
 destruct inner as [d paid]. exists(GroundEmitRules.universal_intro m G _ d);cbn[peak].
 apply Nat.max_lub;[apply rank_all|exact paid]. Defined.

Theorem all_no m G i (small:i<=N) (bad:forall C,ticket k C(neg(F m(numeral i)))) : ticket k G(neg(all_at b F m)).
Proof.
 apply has_neg;[change(Nat.max 4(Nat.max 13(Nat.max 7(level(F(S m)(variable fzero)))))+1<=k);rewrite rank;lia|].
 pose proof(inst _ (numeral i) k (@assume m (all_at b F m::G) (all_at b F m) k (or_introl eq_refl) (rank_all m) :
   ticket k (all_at b F m::G)(all_at b F m))) as found.
 change(ticket k (all_at b F m::G) (implication (instantiate(range b m)(numeral i))(instantiate(F(S m)(variable fzero))(numeral i)))) in found.
 rewrite open_range,stable_F in found. apply(opposite (F m(numeral i)) k);[eapply mp;[exact found|apply number_below,small]|apply bad]. Defined.

Theorem some_yes m G i (small:i<=N)(good:ticket k G(F m(numeral i))) : ticket k G(some_at b F m).
Proof.
 set(P:=conjunction (range b m)(F(S m)(variable fzero))).
 assert(hit:ticket k G(instantiate P(numeral i))).
 { change(ticket k G(conjunction(instantiate(range b m)(numeral i))(instantiate(F(S m)(variable fzero))(numeral i)))).
   rewrite open_range,stable_F. apply both;[change(S(Nat.max 7(Nat.max(S(level(F m(numeral i))))1))<=k);rewrite rank;lia|apply number_below,small|exact good]. }
 destruct hit as [d paid]. exists(GroundEmitRules.existential_intro m G P (numeral i) d); cbn [peak].
 apply Nat.max_lub;[change(level(some_at b F m)<=k);pose proof(rank_some m);lia|exact paid]. Defined.

Theorem some_no m G (bad:forall i,i<=N->forall j C,ticket k C(neg(F j(numeral i)))) : ticket k G(neg(some_at b F m)).
Proof.
 apply has_neg;[apply rank_some|]. set(T:=some_at b F m::G).
 set(P:=conjunction (range b m)(F(S m)(variable fzero))). set(U:=P::map(frename fsucc)T).
 assert(held:ticket k U P).
 { apply assume;[now left|]. change(S(Nat.max 7(Nat.max(S(level(F(S m)(variable fzero))))1))<=k);rewrite rank;lia. }
 assert(deny:ticket k U falsity).
 { apply(below U falsity (variable fzero) N k ltac:(lia));[change(3<=k);lia| |].
   - apply range_num. eapply GroundProofLogic.left;[change(6<=k);lia|exact held].
   - intros i small. apply(opposite(F(S m)(numeral i)) k);[|apply bad,small].
     eapply(transport (F _ (variable fzero))(F _) (stable_F _) (variable fzero)(numeral i) k).
     + apply assume;[now left|change(6<=k);lia].
     + apply GroundProofLogic.under. eapply GroundProofLogic.right;[rewrite rank;lia|exact held]. }
 destruct deny as [d paid]. assert(fee:level(some_at b F m)<=k)by(pose proof(rank_some m);lia).
 destruct (@assume m T (some_at b F m) k (or_introl eq_refl) fee : ticket k T (some_at b F m)) as [p fit].
 exists(GroundEmitRules.existential_elim m T P falsity p d);cbn[peak];change(Nat.max 1(Nat.max(peak p)(peak d))<=k);lia.
Defined.
End Binders.
Print Assumptions all_yes.
Print Assumptions some_no.
