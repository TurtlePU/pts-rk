(** Rigidity and order reflection on the actual natural ordinals of the
    intersection cut. The induction formulas are the original Hw templates. *)
From Hw Require Import Theories Syntax HSetoidSemantics HInterpretation
 HSetoidCardinalRelations HOrdinalCardinalComparison.
From Pi1Limits Require RelativeDomain RelativeHLogic RelativeR RelativeRecovery
 RelativeCardCore RelativeCardSets RelativeCardOrdinals RelativeCardFiniteCore
 RelativeCardZero RelativeCardIdentity RelativeCardPoint RelativeCardOrder
 RelativeCardMaps RelativeCardSchemeCut.
Unset Implicit Arguments.
Section Objects.
Variable B : Prop.
Variable M : h_setoid_structure.
Variable hm : RelativeRecovery.laws B M.
Local Abbreviation E := (RelativeHLogic.eqv B M).
Local Abbreviation R := (RelativeHLogic.member B M).
Local Abbreviation J := (RelativeR.J B).
Local Abbreviation N := (RelativeCardOrdinals.natural_core B M).
Local Abbreviation succ := (RelativeCardOrdinals.successor B M).
Local Abbreviation empty_set := (RelativeCardOrdinals.empty_set B M).
Local Abbreviation eqc := (RelativeCardZero.equivalent B M).
Local Abbreviation below := (RelativeCardZero.below B M).
Local Abbreviation reads := (RelativeRecovery.interpret B M).
Local Abbreviation ext := (hs_extend M).
Local Abbreviation core_at := (RelativeCardCore.natural_in_core B M hm).
Local Abbreviation refl := (RelativeHLogic.refl B M hm).
Local Abbreviation sym := (RelativeHLogic.sym B M hm).
Local Abbreviation trans := (RelativeDomain.trans B M hm).
Local Abbreviation mem_eq := (RelativeHLogic.mem_congr B M hm).
Definition ordinal_le a b := J (R a b \/ E a b).
Lemma member_of_segment x y b (nb:N b) (xy:R x y) (yb:ordinal_le y b) : R x b.
Proof.
 intro no;apply yb;intros [member|same].
 - exact (proj1(proj1(proj1 nb)) y member x xy no).
 - exact (proj1(mem_eq x x y b (refl x) same) xy no).
Qed.
Lemma successors x y s t (xs:succ x s)(yt:succ y t)(same:E x y):E s t.
Proof.
 apply RelativeCardSets.extensional;[exact hm|]. intro z;rewrite (xs z),(yt z).
 apply RelativeR.congr. split;intros [e|m].
 - left;exact(trans z x y e same).
 - right;exact(proj1(mem_eq z z x y (refl z) same) m).
 - left;exact(trans z y x e (sym x y same)).
 - right;exact(proj2(mem_eq z z x y (refl z) same) m).
Qed.
Lemma empty_equal e c (ee:empty_set e)(ec:empty_set c):E e c.
Proof.
 apply RelativeCardSets.extensional;[exact hm|]. intro z;split;intros m no;[exact(ee z m)|exact(ec z m)].
Qed.
Lemma rigidity_read v:
 reads v hcs_ordinal_rigidity_template <->
 forall c, ordinal_le c (v 1) -> eqc (v 0) c -> E (v 0) c.
Proof.
 unfold hcs_ordinal_rigidity_template. split;intros h c bound mapped.
 - apply(h c);[apply RelativeHLogic.alternative;exact bound|apply RelativeCardZero.equiv_read;exact mapped].
 - apply(h c);[apply RelativeHLogic.alternative in bound;exact bound|apply RelativeCardZero.equiv_read in mapped;exact mapped].
Qed.
Theorem equality a b (na:N a)(nb:N b):eqc a b <-> E a b.
Proof.
 split;[|apply RelativeCardIdentity.from_equality;[exact hm|exact(core_at a na)]].
 assert(all:forall x,N x->reads(ext x(fun _=>b))hcs_ordinal_rigidity_template).
 { apply(RelativeCardSchemeCut.nat_induction B M hm _ _ hcs_ordinal_rigidity_language).
   - intros e ne ee;apply(proj2(rigidity_read _));cbn[hs_extend].
     intros c bound hit. apply(empty_equal e c ee).
     intros z zc. apply(RelativeCardMaps.read B M e c hit);intros[f [_ onto _ _]].
     apply(onto z zc);intros[y [ye _]];exact(ee y ye).
   - intros x s nx ns xs h;apply(proj2(rigidity_read _));cbn[hs_extend].
     pose proof(proj1(rigidity_read _) h) as ih;cbn[hs_extend]in ih.
     intros c bound hit no. apply bound;intros lower.
     pose proof(proj2(proj1 nb) c lower)as view.
     apply RelativeHLogic.alternative in view;apply view;intros [pred|ez].
     + apply RelativeHLogic.existential in pred;apply pred;intros [d row].
       apply RelativeHLogic.conjunction in row as[_ dc];apply RelativeCardOrdinals.succ_read in dc.
       pose proof(RelativeCardOrdinals.self_in_successor B M hm d c dc)as inside.
       pose proof(member_of_segment d c b nb inside bound)as db.
       pose proof(RelativeCardFiniteCore.natural_member B M hm b d nb db)as nd.
       assert(mapped:eqc x d).
       { apply(RelativeCardPoint.remove B M hm x d x d s c (core_at x nx)(core_at d nd));
         [apply RelativeCardPoint.apart;exact hm|apply RelativeCardPoint.apart;exact hm|
          apply RelativeCardPoint.literal;exact xs|apply RelativeCardPoint.literal;exact dc|exact hit]. }
       exact(successors x d s c xs dc (ih d (RelativeR.unit _ _ (or_introl db)) mapped) no).
     + exact(proj1(RelativeCardZero.empty_equiv B M s c ez)hit x
         (RelativeCardOrdinals.self_in_successor B M hm x s xs)).
 }
 exact(proj1(rigidity_read _) (all a na) b (RelativeR.unit _ _ (or_intror(refl b)))).
Qed.
Lemma order_read v:reads v hcs_ordinal_order_template <->
 (below (v 1)(v 0) -> ordinal_le (v 1)(v 0)).
Proof.
 unfold hcs_ordinal_order_template. split;intros h row.
 - apply(proj1(RelativeHLogic.alternative B M v (mem(Var 1)(Var 0))(Eq(Var 1)(Var 0))));apply h,RelativeCardZero.order_read;exact row.
 - apply RelativeHLogic.alternative,h;apply RelativeCardZero.order_read in row;exact row.
Qed.
Theorem order a b (na:N a)(nb:N b):below a b <-> ordinal_le a b.
Proof.
 split.
 - assert(all:forall x,N x->reads(ext x(fun _=>a))hcs_ordinal_order_template).
   { apply(RelativeCardSchemeCut.nat_induction B M hm _ _ hcs_ordinal_order_language).
     - intros e ne ee;apply(proj2(order_read _));intros low.
       apply RelativeR.unit;right;apply empty_equal;[exact(proj1(RelativeCardZero.empty_order B M a e ee)low)|exact ee].
     - intros x s nx ns xs h;apply(proj2(order_read _));intros low no.
       pose proof(proj1(order_read _) h)as ih.
       apply(proj1(RelativeCardOrder.next B M hm a x s (core_at a na)(core_at x nx)(core_at s ns) xs)low).
       intros [ax|eq].
       + apply(ih ax);intros [ax'|ax'];apply no;left;apply xs,RelativeR.unit;auto.
       + apply no;right;exact(proj1(equality a s na ns)eq). }
   exact(proj1(order_read _)(all b nb)).
 - intros ab no;apply no;exists a;split.
   + intros x xa;exact(member_of_segment x a b nb xa ab).
   + exact(RelativeCardIdentity.reflexive B M hm a (core_at a na)).
Qed.
End Objects.
Print Assumptions equality.
Print Assumptions order.
