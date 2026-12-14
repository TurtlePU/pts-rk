(** Cardinal addition at a fixed pair of tags. Shrinking a successor sum
    yields an ordinal predecessor below the actual output under J_B. *)
From Hw Require Import Theories Syntax HSetoidSemantics.
From Pi1Limits Require RelativeDomain RelativeHLogic RelativeR RelativeRecovery
 RelativeCardCore RelativeCardZero RelativeCardCompose RelativeCardPoint RelativeCardSets
 RelativeCardIdentity RelativeCardTerms RelativeCardAtoms RelativeCardTables RelativeCardExtend
 RelativeCardOrdinals RelativeCardOrdinalTests RelativeCardOrdinalWitness RelativeCardSum
 RelativeCardImage RelativeCardReadAtoms.
Unset Implicit Arguments.
Section Objects.
Variable B:Prop.
Variable M:h_setoid_structure.
Variable hm:RelativeRecovery.laws B M.
Local Abbreviation E := (RelativeHLogic.eqv B M).
Local Abbreviation R := (RelativeHLogic.member B M).
Local Abbreviation J := (RelativeR.J B).
Local Abbreviation core := (RelativeCardCore.core B M).
Local Abbreviation N := (RelativeCardOrdinals.natural_core B M).
Local Abbreviation eqc := (RelativeCardZero.equivalent B M).
Local Abbreviation ord := (RelativeCardOrdinalTests.ordinal_le B M).
Local Abbreviation succ := (RelativeCardOrdinals.successor B M).
Local Abbreviation refl := (RelativeHLogic.refl B M hm).
Local Abbreviation full := (RelativeCardCore.natural_in_core B M hm).
Local Abbreviation idc := (RelativeCardIdentity.reflexive B M hm).
Local Abbreviation inverse := (RelativeCardCompose.inverse B M hm).
Local Abbreviation compose := (RelativeCardCompose.compose B M hm).
Local Abbreviation sub := (RelativeCardSets.included B M).
Lemma transitive a b c (nc:N c)(ab:ord a b)(bc:ord b c):ord a c.
Proof.
 intro no;apply ab;intros[member|same].
 - apply no;left;exact(RelativeCardOrdinalTests.member_of_segment B M hm a b c nc member bc).
 - apply bc;intros[member|same'].
   + apply no;left;exact(proj2(RelativeHLogic.mem_congr B M hm a b c c same (refl c))member).
   + apply no;right;exact(RelativeDomain.trans B M hm a b c same same').
Qed.
Variables l r:hs_carrier M.
Variables (cl:core l)(cr:core r)(apart:E l r->B).
Local Abbreviation sum := (RelativeCardTerms.binary B M l r 0).
Local Abbreviation plus := (RelativeCardReadAtoms.binary_result B M l r 0).
Local Abbreviation choose := (fun a b=>RelativeCardTables.coproduct B M hm l r a b cl cr).

Lemma at_row a b c p (row:sum a b p):plus a b c <-> eqc p c.
Proof.
 split.
 - intros h;apply RelativeHLogic.stable;intro no;apply h;intros[q [other eq]].
   apply no,(RelativeCardAtoms.eq_move B M hm q c p c);[|apply refl|exact eq].
   apply RelativeCardSets.extensional;[exact hm|intro x;rewrite(other x),(row x);reflexivity].
 - intro eq;apply RelativeR.unit;exists p;auto.
Qed.
Lemma zero a e d (na:N a)(ne:N e)(nd:N d)(empty:RelativeCardOrdinals.empty_set B M e):
 plus a e d <-> E d a.
Proof.
 assert(all:J(plus a e d <-> E d a)).
 { intro no;apply(choose a e (full a na)(full e ne));intros[p [cp tagged]].
   assert(pa:eqc p a).
   { apply(RelativeCardCompose.copy B M hm l a p cl (full a na)cp).
     intro x;split.
     - intros h deny;apply(proj1(tagged x)h);intros[left|[y [ye _]]];[apply deny,left|exact(empty y ye)].
     - intro h;apply tagged;intro deny;apply h;intro left;apply deny;now left. }
   apply no;rewrite(at_row a e d p tagged),<-(RelativeCardOrdinalTests.equality B M hm d a nd na).
   split;intro eq.
   - apply(compose d p a (full d nd)(full a na)(inverse p d cp(full d nd)eq)pa).
   - apply(compose p a d cp(full d nd)pa(inverse d a(full d nd)(full a na)eq)). }
 split;intros h deny;apply all;intros[f g];[exact(f h deny)|exact(g h deny)].
Qed.
Lemma next_equation a n s q d (na:N a)(nn:N n)(ns:N s)(nq:N q)(nd:N d)
 (step:succ n s)(before:plus a n q):plus a s d <-> succ q d.
Proof.
 assert(all:J(plus a s d <-> succ q d)).
 { intro no;apply(choose a n(full a na)(full n nn));intros[p [cp hp]].
   apply(choose a s(full a na)(full s ns));intros[y [cy hy]].
   apply(RelativeCardTerms.succ_total B M hm p cp);intros[z [cz pz]].
   apply(RelativeCardOrdinals.successor_core B M hm q nq);intros[t [qt nt]].
   pose proof(proj1(at_row a n q p hp)before)as pq.
   pose proof(RelativeCardSum.next B M hm l r a n s p y z cr(full n nn)cp cy cz apart step hp hy pz)as yz.
   pose proof(RelativeCardExtend.add_point B M hm p q p q z t cp(full q nq)cz(full t nt)
     (RelativeCardPoint.apart B M hm p)(RelativeCardPoint.apart B M hm q)
     (RelativeCardPoint.literal B M p z pz)(RelativeCardPoint.literal B M q t qt)pq)as zt.
   pose proof(compose y z t cy(full t nt)yz zt)as yt.
   apply no;rewrite(at_row a s d y hy);split.
   - intro yd. apply(proj1(RelativeCardOrdinalWitness.successor B M hm q d nq nd)),RelativeR.unit.
     exists t;split;[exact qt|exact(compose t y d(full t nt)(full d nd)(inverse y t cy(full t nt)yt)yd)].
   - intro qd. apply(compose y t d cy(full d nd)yt).
     apply(proj2(RelativeCardOrdinalTests.equality B M hm t d nt nd)).
     exact(RelativeCardOrdinalTests.successors B M hm q q t d qt qd(refl q)). }
 split.
 - intro h;apply(proj1(RelativeCardOrdinalWitness.successor B M hm q d nq nd)).
   intro deny;apply all;intros[f _]. exact(proj2(RelativeCardOrdinalWitness.successor B M hm q d nq nd)(f h)deny).
 - intros h deny;apply all;intros[_ g];exact(g h deny).
Qed.

Theorem predecessor a n s d (na:N a)(nn:N n)(ns:N s)(nd:N d)(step:succ n s)(after:plus a s d):
 J(exists q,N q /\ ord q d /\ plus a n q /\ succ q d).
Proof.
 intro deny;apply(choose a n(full a na)(full n nn));intros[p [cp before]].
 apply(choose a s(full a na)(full s ns));intros[y [cy later]].
 apply(RelativeCardTerms.succ_total B M hm p cp);intros[z [cz pz]].
 pose proof(RelativeCardSum.next B M hm l r a n s p y z cr(full n nn)cp cy cz apart step before later pz)as yz.
 pose proof(compose z y d cz(full d nd)(inverse y z cy cz yz)(proj1(at_row a s d y later)after))as zd.
 assert(low:RelativeCardZero.below B M p z).
 { apply RelativeR.unit;exists p;split;[intros x member;apply pz,RelativeR.unit;now right|exact(idc p cp)]. }
 apply(RelativeCardOrdinalWitness.downward B M hm p d cp nd
    (RelativeCardImage.order B M hm p z p d cp cp cz(full d nd)(idc p cp)zd low)).
 intros[q [nq [bound pq]]]. pose proof(proj2(at_row a n q p before)pq)as old.
 apply deny;exists q;split;[exact nq|];split;[exact bound|];split;[exact old|].
 exact(proj1(next_equation a n s q d na nn ns nq nd step old)after).
Qed.
End Objects.
Print Assumptions zero.
Print Assumptions next_equation.
Print Assumptions predecessor.
