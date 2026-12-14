(** Adding a fresh point preserves and reflects cardinal equality. The
    cancellation graph reroutes the unique edge hitting the deleted point. *)
From Stdlib Require Import Lists.List.
From Hw Require Import Theories Syntax HOrdinalGraphs HSetoidSemantics HSetoidCardinalRelations HCardinalBoundedFormulas.
From Pi1Limits Require RelativeDomain RelativeHLogic RelativeR RelativeRecovery RelativeCardSets RelativeCardCore
 RelativeCardOrdinals RelativeCardPairs RelativeCardTables RelativeCardTerms RelativeCardValues RelativeCardZero
 RelativeCardIdentity RelativeCardOrdered RelativeCardMaps RelativeCardInduction RelativeCardCompose RelativeCardLanguage.
Import ListNotations.
Unset Implicit Arguments.
Section Objects.
Variable B:Prop.
Variable M:h_setoid_structure.
Variable hm:RelativeRecovery.laws B M.
Local Abbreviation X := (hs_carrier M).
Local Abbreviation E := (RelativeHLogic.eqv B M).
Local Abbreviation R := (RelativeHLogic.member B M).
Local Abbreviation J := (RelativeR.J B).
Local Abbreviation reads := (RelativeRecovery.interpret B M).
Local Abbreviation core := (RelativeCardCore.core B M).
Local Abbreviation ordered := (RelativeCardPairs.opair B M).
Local Abbreviation edge := (RelativeCardIdentity.edge B M).
Local Abbreviation eqc := (RelativeCardZero.equivalent B M).
Local Abbreviation df := (RelativeCardMaps.definable B M).
Local Abbreviation iso := (RelativeCardMaps.iso B M).
Local Abbreviation refl := (RelativeHLogic.refl B M hm).
Local Abbreviation sym := (RelativeHLogic.sym B M hm).
Local Abbreviation trans := (RelativeDomain.trans B M hm).
Local Abbreviation sub := (RelativeCardSets.included B M).
Local Abbreviation succ := (RelativeCardOrdinals.successor B M).
Local Abbreviation tm := (hs_term_denote M).

Definition adjoin a u s:=forall x,R x s <-> J(R x a \/ E x u).
Lemma old a u s (join:adjoin a u s):sub a s.
Proof. intros x xa;apply join,RelativeR.unit;now left. Qed.
Lemma tip a u s (join:adjoin a u s):R u s.
Proof. apply join,RelativeR.unit;right;apply refl. Qed.
Lemma literal a s (next:succ a s):adjoin a a s.
Proof. intro x;rewrite(next x);apply RelativeR.congr;tauto. Qed.
Lemma apart a:R a a -> B.
Proof. exact(RelativeCardInduction.founded_irreflexive B M hm a (RelativeCardInduction.all_founded B M hm a)). Qed.
Lemma absent a u (fresh:R u a->B) x (xa:R x a)(xu:E x u):B.
Proof. apply fresh. exact(proj1(RelativeHLogic.mem_congr B M hm x u a a xu(refl a)) xa). Qed.
Definition patch f u v x y := J(edge f x y \/ (edge f x v /\ edge f u y)).
Lemma patch_def f u v:df(patch f u v).
Proof. apply RelativeCardLanguage.two. unfold patch. apply RelativeCardLanguage.either;
 [|apply RelativeCardLanguage.both];apply (RelativeCardLanguage.at_relation B M _ (RelativeCardCompose.edge_def B M f)
   (inl 0)(inl 1)) || first
 [apply (RelativeCardLanguage.at_relation B M _ (RelativeCardCompose.edge_def B M f)(inl 0)(inr v))
 |apply (RelativeCardLanguage.at_relation B M _ (RelativeCardCompose.edge_def B M f)(inr u)(inl 1))].
Qed.
Theorem remove a b u v s t (ca:core a)(cb:core b)(fr:R u a->B)(gr:R v b->B)
 (js:adjoin a u s)(jt:adjoin b v t)(eq:eqc s t):eqc a b.
Proof.
 pose proof (old a u s js) as inc. pose proof (old b v t jt) as inc'.
 pose proof (tip a u s js) as us. pose proof (tip b v t jt) as vt.
 apply RelativeHLogic.stable;intro no. apply (RelativeCardMaps.read B M s t eq);intros [f [ft fb fu fi]].
 apply no,(RelativeCardMaps.realize B M hm a b _ ca cb (patch_def f u v));constructor.
 - intros x xa deny. apply(ft x(inc x xa));intros [y [yt xy]]. apply (proj1(jt y)yt);intros [yb|yv].
   + apply deny;exists y;split;[exact yb|apply RelativeR.unit;now left].
   + pose proof(RelativeCardCompose.edge_move B M hm f x y x v (refl x)yv xy)as xv.
     apply(ft u us);intros [z [zt uz]]. apply(proj1(jt z)zt);intros [zb|zv].
     * apply deny;exists z;split;[exact zb|apply RelativeR.unit;right;auto].
     * apply(absent a u fr x xa). apply(fi x u v(inc x xa)us vt xv).
       exact(RelativeCardCompose.edge_move B M hm f u z u v(refl u)zv uz).
 - intros y yb deny. apply(fb y(inc' y yb));intros [x [xs xy]]. apply(proj1(js x)xs);intros [xa|xu].
   + apply deny;exists x;split;[exact xa|apply RelativeR.unit;now left].
   + pose proof(RelativeCardCompose.edge_move B M hm f x y u y xu(refl y)xy)as uy.
     apply(fb v vt);intros [z [zs zv]]. apply(proj1(js z)zs);intros [za|zu].
     * apply deny;exists z;split;[exact za|apply RelativeR.unit;right;auto].
     * apply(absent b v gr y yb). apply(fu u y v us(inc' y yb)vt uy).
       exact(RelativeCardCompose.edge_move B M hm f z v u v zu(refl v)zv).
 - intros x y z xa yb zb p q deny. apply p;intros [xy|[xv uy]];apply q;intros [xz|[xv' uz]].
   + exact(fu x y z(inc x xa)(inc' y yb)(inc' z zb) xy xz deny).
   + exact(absent b v gr y yb (fu x y v(inc x xa)(inc' y yb)vt xy xv')).
   + exact(absent b v gr z zb (fu x z v(inc x xa)(inc' z zb)vt xz xv)).
   + exact(fu u y z us(inc' y yb)(inc' z zb)uy uz deny).
 - intros x y z xa ya zb p q deny. apply p;intros [xz|[xv uz]];apply q;intros [yz|[yv uz']].
   + exact(fi x y z(inc x xa)(inc y ya)(inc' z zb)xz yz deny).
   + exact(absent a u fr x xa (fi x u z(inc x xa)us(inc' z zb)xz uz')).
   + exact(absent a u fr y ya (fi y u z(inc y ya)us(inc' z zb)yz uz)).
   + exact(fi x y v(inc x xa)(inc y ya)vt xv yv deny).
Qed.
Theorem successor_injective l r a b w (cl:core(tm w l))(cr:core(tm w r))(env:forall i,core(w i)):
 reads w (hcf_translate l r (Imp (Eq (Fn1 0 a)(Fn1 0 b))(Eq a b))).
Proof.
 intro equal. apply RelativeCardZero.expression in equal. apply RelativeCardZero.expression.
 intro no;apply equal;intros [s [t [vs [vt st]]]]. apply RelativeCardZero.equiv_read in st.
 apply RelativeCardTerms.unary_value in vs,vt. apply vs;intros [x [ax sx]]. apply vt;intros [y [by_ sy]].
 apply no;exists x,y;split;[exact ax|];split;[exact by_|]. apply RelativeCardZero.equiv_read.
 apply (remove x y x y s t);try apply apart;try apply literal;auto.
 - exact(RelativeCardValues.in_core B M hm l r a w x cl cr env ax).
 - exact(RelativeCardValues.in_core B M hm l r b w y cl cr env by_).
Qed.
End Objects.
Print Assumptions remove.
Print Assumptions successor_injective.
