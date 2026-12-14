(** The endpoint below a positive rank is attained by a genuine member.
    All quantified arithmetic operations are in the original R calculus. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Robinson Require Import FiniteFold.
From Uniform Require Import Language.
From UniformLogic Require Branch.
From UniformTarget Require Cut.
From UniformTest Require Order.
From UniformReadback Require Boundary.
From HierarchyTest Require Graphs Language CarrierLaw.
From RankWitness Require StandardMember.
From RankCut Require Import Arithmetic Kernel.
Import FirstOrder FunctionalSyntax ListNotations.
Local Abbreviation lhs x := (conjunction_left _ _ _ _ x).
Local Abbreviation rhs x := (conjunction_right _ _ _ _ x).
Local Abbreviation app x y := (implication_elim _ _ _ _ x y).
Definition coord a h:=atom Coord a h a h.
Definition seg c:=atom Seg c c c c.
Definition fitsAt c a h:=meet(seg c)(meet(leq a c)(leq h c)).
Definition witness c a h j r := meet(leq j c)(meet(leq r c)(meet(coord j r)
 (meet(atom Digit a j a j)(atom Floor r h r h)))).
Lemma left H p q:seq H(meet p q)->seq H p.
Proof. intros h n v;exact(lhs(h n v)). Qed.
Lemma right H p q:seq H(meet p q)->seq H q.
Proof. intros h n v;exact(rhs(h n v)). Qed.
Lemma pair H p q:seq H p->seq H q->seq H(meet p q).
Proof. intros a b n v;apply conjunction_intro;[apply a|apply b]. Qed.
Lemma bounds H a h c (fa:(a=?c)=false)(fh:(h=?c)=false) :
 seq H(named a h)->seq H(ex c(fitsAt c a h)).
Proof. intros nm n v;cbn [read fitsAt seg leq read_atom];unfold up,set;rewrite Nat.eqb_refl,fa,fh;exact(rhs(nm n v)). Qed.
Lemma named_at H a h c :seq H(coord a h)->seq H(fitsAt c a h)->seq H(named a h).
Proof. intros co fit n v;apply conjunction_intro;[apply co|].
 apply(existential_intro _ _ _ (v c));unfold instantiate;rewrite fits_sub,!instance_shift_term;apply fit. Qed.
Definition partial {n} (c a:term n):formula n := universal(implication(less_equal(variable fzero)(trename fsucc c))
 (implication(shape(trename fsucc a)(variable fzero))(implication(neg(equal(variable fzero)zero))
 (record(trename fsucc c)(trename fsucc a)(variable fzero))))).
Lemma partial_sub {n m}(f:Fin n->term m)c a :fsubst f(partial c a)=partial(tsubst f c)(tsubst f a).
Proof. unfold partial;cbn [fsubst tsubst fin_match lift_sub neg];rewrite shape_sub,record_sub,!lift_tm;reflexivity. Qed.
Lemma access {n} G (c a h:term n) (fit:derives G(fits c a h))(co:derives G(coordinate a h))
 (positive:derives G(neg(equal h zero))):derives G(record c a h).
Proof.
 pose proof(rhs(lhs fit))as checked.
 change (derives G(universal(implication(less_equal(variable fzero)(trename fsucc c))
 (partial(trename fsucc c)(variable fzero)))))in checked.
 pose proof(universal_elim _ _ _ a checked)as one;unfold instantiate in one;
 cbn [fsubst tsubst fin_match]in one;rewrite partial_sub,instance_shift_term in one.
 pose proof(universal_elim _ _ _ h (app one(lhs(rhs fit))))as two;unfold instantiate in two;
 cbn [fsubst tsubst fin_match neg]in two;rewrite shape_sub,record_sub,!instance_shift_term in two.
 exact(app(app(app two(rhs(rhs fit)))(lhs co))positive). Qed.
Lemma positive {n} G(k h:term n):derives G(Order.member k h)->derives G(neg(equal h zero)).
Proof. intros lt;apply implication_intro.
 pose(F:=Order.member(trename fsucc k)(variable (@fzero n))).
 assert(inst:forall t,instantiate F t=Order.member k t)by(intro;unfold instantiate,F;rewrite lt_sub,instance_shift_term;reflexivity).
 assert(bad:derives(equal h zero::G)(Order.member k zero)).
 { rewrite <-inst;eapply equality_replace;[apply here_rule|rewrite inst;apply under;exact lt]. }
 eapply (StandardMember.predecessors _ k 0);[exact bad|intros;lia]. Qed.
Lemma floor_at {n} G(r h k:term n)(f:derives G(floor r h))(lt:derives G(Order.member k h))
 (b:derives G(Graphs.band k k)):derives G(less_equal k r).
Proof. pose proof(universal_elim _ _ _ k (rhs f))as law;unfold instantiate in law;
 cbn [fsubst]in law;rewrite lt_sub,HierarchyTest.Language.band_sub,!instance_shift_term in law;exact(app(app law lt)b). Qed.
Lemma order_rank {n} G(a h:term n)(nm:derives G(name a h)):derives G(Uniform.Selector.good h).
Proof. exact(lhs(rhs(rhs(lhs nm)))). Qed.
Lemma strict_le {n} G (x y z:term n)(gy:derives G(Uniform.Selector.good y))
 (gz:derives G(Uniform.Selector.good z))(xy:derives G(Order.member x y))(yz:derives G(less_equal y z)):
 derives G(Order.member x z).
Proof. apply conjunction_intro;[eapply Cut.below_twice;[exact gz|exact yz|exact(lhs xy)]|].
 apply implication_intro. eapply implication_elim;[apply under;exact(rhs xy)|].
 apply Boundary.antisymmetric;[apply under;exact gy|apply under;exact(lhs xy)|].
 pose(F:=less_equal(trename fsucc y)(variable (@fzero n))).
 assert(inst:forall t,instantiate F t=less_equal y t)by(intro;unfold instantiate,F;cbn [fsubst tsubst fin_match];now rewrite instance_shift_term).
 rewrite <-inst;eapply equality_replace;[apply eq_sym_rule,here_rule|rewrite inst;apply under;exact yz]. Qed.
Lemma opposite {n} G (k h:term n)(g:derives G(Uniform.Selector.good k))(no:derives G(neg(Order.member k h))):
 derives G(less_equal h k).
Proof. eapply disjunction_elim;[apply Cut.compare_at;exact g|apply here_rule|].
 apply classical,implication_intro. eapply implication_elim;[apply under,under;exact no|].
 apply conjunction_intro;[apply under,here_rule|]. apply implication_intro.
 eapply implication_elim;[apply under,here_rule|].
 pose(F:=less_equal(variable (@fzero n))(trename fsucc k)).
 assert(inst:forall t,instantiate F t=less_equal t k)by(intro;unfold instantiate,F;cbn [fsubst tsubst fin_match];now rewrite instance_shift_term).
 rewrite <-(inst h);apply (equality_replace _ _ F k h);[apply here_rule|rewrite (inst k);apply under,under,under,Cut.reflexive;exact g]. Qed.
Lemma conflict {n} G (x y:term n)(g:derives G(Uniform.Selector.good y))(xy:derives G(Order.member x y))(yx:derives G(less_equal y x)):
 derives G falsity.
Proof. exact(app(rhs xy)(Boundary.antisymmetric G y x g(lhs xy)yx)). Qed.
Lemma witness_name H c a h j r : seq H(seg c)->seq H(witness c a h j r)->seq H(named j r).
Proof. intros cap row;eapply named_at with(c:=c);[exact(left _ _ _(right _ _ _(right _ _ _ row)))|].
 apply pair;[exact cap|apply pair;[exact(left _ _ _ row)|exact(left _ _ _(right _ _ _ row))]]. Qed.
Lemma witness_edge H c a h j r:seq H(witness c a h j r)->seq H(edge j r a h).
Proof. intros known n v;pose proof(rhs(rhs(rhs(known n v))))as row;apply conjunction_intro;
 [exact(lhs(rhs row))|apply disjunction_right;exact(rhs(lhs row))]. Qed.
Lemma witness_floor H c a h j r b k:seq H(witness c a h j r)->seq H(named b k)->seq H(less k h)->seq H(leq k r).
Proof. intros known nm lt n v;eapply floor_at;[exact(rhs(rhs(rhs(rhs(known n v)))))|apply lt|exact(rhs(lhs(lhs(nm n v))))]. Qed.
Lemma hpair H p q:seq H p->seq H q->seq H(andH p q).
Proof. intros a b n v;apply implication_intro;eapply implication_elim;[eapply implication_elim;[apply here_rule|apply under,a]|apply under,b]. Qed.
Lemma hleft H p q:seq H(andH p q)->seq H p.
Proof. intros a n v;apply classical,implication_intro;eapply implication_elim;[apply under,a|].
 apply implication_intro,implication_intro;eapply implication_elim;[apply under,under,here_rule|apply under,here_rule]. Qed.
Lemma hright H p q:seq H(andH p q)->seq H q.
Proof. intros a n v;apply classical,implication_intro;eapply implication_elim;[apply under,a|].
 apply implication_intro,under,here_rule. Qed.
Lemma dne H p:seq(never p::H)bot->seq H p.
Proof. intros u n v;apply classical,implication_intro,u. Qed.
Lemma to_full H x k h:seq H(less k h)->seq H(edge x k h h).
Proof. intros lt n v;apply conjunction_intro;[apply lt|apply disjunction_left,equality_refl]. Qed.
Lemma from_edge H x k a h:seq H(edge x k a h)->seq H(less k h).
Proof. intros e n v;exact(lhs(e n v)). Qed.
Ltac fresh_ex i j p := eapply (useEx _ i j p);[reflexivity|reflexivity|reflexivity| |].
Lemma access_at H c a h k (P:prop)
 (rep:forall n v,@read n v P=record(v c)(v a)(v h)):
 seq H(fitsAt c a h)->seq H(named a h)->seq H(less k h)->seq H P.
Proof. intros f nm lt n v;rewrite rep;apply access;[apply f|exact(lhs(nm n v))|eapply positive;apply lt]. Qed.
Lemma lift_less H k y h z j:seq H(named y h)->seq H(named z j)->seq H(less k h)->seq H(leq h j)->seq H(less k j).
Proof. intros n1 n2 lt le n v;eapply strict_le;[eapply order_rank;apply n1|eapply order_rank;apply n2|apply lt|apply le]. Qed.
