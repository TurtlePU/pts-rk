(** On a bounded ordinal output, the preceding product or powerset has a
    natural ordinal representative below that very output. Both operations
    advance by a tagged sum, with one or both summands equal to the old value. *)
From Hw Require Import Theories Syntax HSetoidSemantics.
From Pi1Limits Require RelativeDomain RelativeHLogic RelativeR RelativeRecovery
 RelativeCardCore RelativeCardSets RelativeCardOrdinals RelativeCardOrdinalTests
 RelativeCardOrdinalWitness RelativeCardZero RelativeCardTerms RelativeCardReadAtoms
 RelativeCardTables RelativeCardIdentity RelativeCardCompose RelativeCardImage
 RelativeCardProduct RelativeCardPower RelativeCardSum.
Unset Implicit Arguments.
Section Objects.
Variable B:Prop.
Variable M:h_setoid_structure.
Variable hm:RelativeRecovery.laws B M.
Local Abbreviation E:=(RelativeHLogic.eqv B M).
Local Abbreviation R:=(RelativeHLogic.member B M).
Local Abbreviation J:=(RelativeR.J B).
Local Abbreviation core:=(RelativeCardCore.core B M).
Local Abbreviation N:=(RelativeCardOrdinals.natural_core B M).
Local Abbreviation succ:=(RelativeCardOrdinals.successor B M).
Local Abbreviation ord:=(RelativeCardOrdinalTests.ordinal_le B M).
Local Abbreviation eqc:=(RelativeCardZero.equivalent B M).
Local Abbreviation sub:=(RelativeCardSets.included B M).
Local Abbreviation full:=(RelativeCardCore.natural_in_core B M hm).
Local Abbreviation cref:=(RelativeCardIdentity.reflexive B M hm).
Local Abbreviation cmp:=(RelativeCardCompose.compose B M hm).
Local Abbreviation inv:=(RelativeCardCompose.inverse B M hm).
Variables l r:hs_carrier M.
Variables (cl:core l)(cr:core r)(apart:E l r->B).
Local Abbreviation plus:=(RelativeCardSum.sum B M l r).
Local Abbreviation add:=(RelativeCardReadAtoms.binary_result B M l r 0).
Definition operation (power:bool) a n p := if power then RelativeCardCore.power B M n p
  else RelativeCardProduct.product B M a n p.
Definition value power a n d := J(exists p,operation power a n p /\ eqc p d).
Definition other (power:bool)(p a:hs_carrier M) := if power then p else a.
Lemma total power a n (ca:core a)(cn:core n):J(exists p,core p /\ operation power a n p).
Proof. destruct power;[apply RelativeCardCore.powerset|apply RelativeCardTables.product];assumption. Qed.
Lemma inclusion power a n s p q (step:succ n s)(before:operation power a n p)(after:operation power a s q):sub p q.
Proof.
 assert(small:sub n s)by(intros u un;apply step,RelativeR.unit;now right).
 destruct power;unfold operation in *.
 - intros z zp;apply after;intros x xz;exact(small x(proj1(before z)zp x xz)).
 - intros z zp;apply after;intro no;apply(proj1(before z)zp);intros[x[y[xa[yn xy]]]].
   apply no;exists x,y;auto.
Qed.
Lemma unique power a n p q (one:operation power a n p)(two:operation power a n q):E p q.
Proof. apply RelativeCardSets.extensional;[exact hm|];destruct power;intro x;exact(iff_trans(one x)(iff_sym(two x))). Qed.
Lemma read_value power a n d p (cp:core p)(cd:core d)(row:operation power a n p):
 value power a n d <-> eqc p d.
Proof.
 split;[|intro pd;apply RelativeR.unit;exists p;auto].
 intros answers;apply RelativeHLogic.stable;intro deny;apply answers;intros[q [other_row qd]].
 pose proof(unique _ _ _ _ _ row other_row)as pq.
 exact(deny(cmp p q d cp cd (RelativeCardIdentity.from_equality B M hm p q cp pq)qd)).
Qed.
Lemma read_sum a b d p (cp:core p)(cd:core d)(row:plus a b p):
 add a b d <-> eqc p d.
Proof.
 split;[|intro pd;apply RelativeR.unit;exists p;auto].
 intros answers;apply RelativeHLogic.stable;intro deny;apply answers;intros[q [qr qd]].
 assert(pq:E p q)by(apply RelativeCardSets.extensional;[exact hm|];intro x;exact(iff_trans(row x)(iff_sym(qr x)))).
 exact(deny(cmp p q d cp cd (RelativeCardIdentity.from_equality B M hm p q cp pq)qd)).
Qed.
Lemma increment power a n s p q t (ca:core a)(cn:core n)(cs:core s)(cp:core p)(cq:core q)(ct:core t)
 (step:succ n s)(before:operation power a n p)(after:operation power a s q)(sum:plus p (other power p a)t):
 eqc q t.
Proof.
 destruct power.
 - exact(RelativeCardPower.next B M hm l r n s p q t cl cr cs cp cq ct apart step before after sum).
 - exact(RelativeCardProduct.next B M hm l r a n s p q t cl cr ca cn cp cq ct apart step before after sum).
Qed.

Theorem succession power a n s d (ca:core a)(nn:N n)(ns:N s)(nd:N d)(step:succ n s):
 value power a s d <-> J(exists y,N y /\ ord y d /\ value power a n y /\ add y (other power y a)d).
Proof.
 pose proof(full n nn)as cn;pose proof(full s ns)as cs;pose proof(full d nd)as cd.
 split;intros at_step deny;apply(total power a n ca cn);intros[p[cp before]];apply(total power a s ca cs);intros[q[cq after]].
 all: assert(co:core(other power p a)) by(destruct power;assumption).
 all: apply(RelativeCardTables.coproduct B M hm l r p (other power p a) cl cr cp co);intros[t[ct sum]].
 all: pose proof(increment _ _ _ _ _ _ _ ca cn cs cp cq ct step before after sum)as qt.
 - pose proof(proj1(read_value _ _ _ _ _ cq cd after)at_step)as qd.
   assert(below:RelativeCardZero.below B M p q).
   { apply RelativeR.unit;exists p;split;[exact(inclusion _ _ _ _ _ _ step before after)|exact(cref p cp)]. }
   pose proof(RelativeCardImage.order B M hm p q p d cp cp cq cd (cref p cp) qd below)as pd.
   apply(RelativeCardOrdinalWitness.downward B M hm p d cp nd pd);intros[y[ny[yd py]]].
   pose proof(full y ny)as cy;assert(cy':core(other power y a))by(destruct power;assumption).
   apply(RelativeCardTables.coproduct B M hm l r y (other power y a) cl cr cy cy');intros[t'[ct' sum']].
   assert(oo:eqc(other power p a)(other power y a))by(destruct power;[exact py|exact(cref a ca)]).
   pose proof(RelativeCardSum.congruent B M hm l r p (other power p a)t y (other power y a)t'
     cl cr cp co ct cy cy' ct' apart sum sum' py oo)as tt'.
   apply deny;exists y;split;[exact ny|split;[exact yd|split]].
   + apply(proj2(read_value _ _ _ _ _ cp cy before)),py.
   + apply(proj2(read_sum _ _ _ _ ct' cd sum')).
     exact(cmp t' t d ct' cd (inv t t' ct ct' tt')(cmp t q d ct cd (inv q t cq ct qt)qd)).
 - apply at_step;intros[y[ny[yd[prev row]]]].
   pose proof(full y ny)as cy;assert(cy':core(other power y a))by(destruct power;assumption).
   apply(RelativeCardTables.coproduct B M hm l r y (other power y a) cl cr cy cy');intros[t'[ct' sum']].
   pose proof(proj1(read_value _ _ _ _ _ cp cy before)prev)as py.
   assert(oo:eqc(other power p a)(other power y a))by(destruct power;[exact py|exact(cref a ca)]).
   pose proof(RelativeCardSum.congruent B M hm l r p (other power p a)t y (other power y a)t'
     cl cr cp co ct cy cy' ct' apart sum sum' py oo)as tt'.
   apply deny;exists q;split;[exact after|].
   exact(cmp q t d cq cd qt(cmp t t' d ct cd tt'(proj1(read_sum _ _ _ _ ct' cd sum')row))).
Qed.
End Objects.
Print Assumptions succession.
