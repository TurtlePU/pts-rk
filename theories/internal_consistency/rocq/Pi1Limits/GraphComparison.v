(** Compare the published product and exponential with their cardinal
    operations by induction on the original H comparison formulas. The
    induction hypothesis only ranges over outputs below the fixed ordinal. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From Hw Require Import Theories Syntax Hilbert HOrdinalGraphs HSetoidSemantics HInterpretation
 HSetoidCardinalOperations HFullNatGraphs HFullNatGraphLaws HFullNatCardinalComparison.
From Pi1Limits Require RelativeDomain RelativeHLogic RelativeR RelativeRecovery RelativeCardCore
 RelativeCardSets RelativeCardOrdinals RelativeCardOrdinalTests RelativeCardOrdinalWitness
 RelativeCardSchemeCut RelativeCardPairs RelativeCardIdentity RelativeCardReadAtoms
 RelativeSumMargin GraphInstall GraphIteration GraphRecursions.
Unset Implicit Arguments.
Section Objects.
Variable B:Prop.
Variable M:h_setoid_structure.
Variable hm:RelativeRecovery.laws B M.
Local Abbreviation reads:=(RelativeRecovery.interpret B M).
Local Abbreviation ext:=(hs_extend M).
Local Abbreviation tm:=(hs_term_denote M).
Local Abbreviation J:=(RelativeR.J B).
Local Abbreviation E:=(RelativeHLogic.eqv B M).
Local Abbreviation R:=(RelativeHLogic.member B M).
Local Abbreviation N:=(RelativeCardOrdinals.natural_core B M).
Local Abbreviation empty_set:=(RelativeCardOrdinals.empty_set B M).
Local Abbreviation succ:=(RelativeCardOrdinals.successor B M).
Local Abbreviation ord:=(RelativeCardOrdinalTests.ordinal_le B M).
Local Abbreviation full:=(RelativeCardCore.natural_in_core B M hm).
Local Abbreviation refl:=(RelativeHLogic.refl B M hm).
Local Abbreviation graph:=(GraphRecursions.graph B M).
Local Abbreviation val:=(GraphIteration.value B M).
Definition test (power:bool) := if power then hfg_exp_comparison_template else hfg_mul_comparison_template.
Definition env (power:bool) a cap := ext (if power then cap else a)(fun _=>cap).
Lemma spec power a cap n : reads(ext n(env power a cap))(test power) <->
 forall z,ord z cap -> (graph power a n z <-> val power a n z).
Proof.
 destruct power;cbn [test].
 - unfold hfg_exp_comparison_template. split;intros all z bound.
   + specialize(all z (proj2(RelativeHLogic.alternative B M (ext z(ext n(env true a cap))) (mem(Var 0)(Var 2))(Eq(Var 0)(Var 2)))bound)).
     apply RelativeCardPairs.iff_read in all. rewrite (GraphRecursions.exp_read B M _ _ _ a) in all.
     unfold hcf_exp_formula,h_instance in all. rewrite RelativeHLogic.substitution,GraphInstall.exponent in all;exact all.
   + apply RelativeHLogic.alternative in bound;apply RelativeCardPairs.iff_read.
     rewrite (GraphRecursions.exp_read B M _ _ _ a).
     unfold hcf_exp_formula,h_instance;rewrite RelativeHLogic.substitution,GraphInstall.exponent;exact(all z bound).
 - unfold hfg_mul_comparison_template. split;intros all z bound.
   + specialize(all z (proj2(RelativeHLogic.alternative B M (ext z(ext n(env false a cap))) (mem(Var 0)(Var 3))(Eq(Var 0)(Var 3)))bound)).
     apply RelativeCardPairs.iff_read in all;rewrite GraphRecursions.mul_read in all.
     unfold hcf_mul_formula,h_instance in all;rewrite RelativeHLogic.substitution,GraphInstall.multiplication in all;exact all.
   + apply RelativeHLogic.alternative in bound;apply RelativeCardPairs.iff_read.
     rewrite GraphRecursions.mul_read.
     unfold hcf_mul_formula,h_instance;rewrite RelativeHLogic.substitution,GraphInstall.multiplication;exact(all z bound).
Qed.
Lemma empty_step power a e d (ne:N e)(nd:N d)(zero:empty_set e):
 GraphRecursions.base B M power d <-> val power a e d.
Proof.
 destruct power.
 - assert(case:forall s,succ e s->N s->
     (GraphRecursions.base B M true d <-> val true a e d)).
   { intros s step ns.
     assert(pow:GraphIteration.operation B M true a e s).
     { intro z;rewrite(step z);split.
       - intros alt x xz no;apply alt;intros [same|ze];[|exact(zero z ze)].
         exact(zero x(proj1(RelativeHLogic.mem_congr B M hm x x z e(refl x)same)xz)).
       - intro sub;apply RelativeR.unit;left;apply RelativeCardOrdinalTests.empty_equal;[exact hm| |exact zero].
         intros x xz;exact(zero x(sub x xz)). }
     rewrite(GraphIteration.read_value B M hm true a e d s(full _ ns)(full _ nd)pow).
     rewrite(RelativeCardOrdinalTests.equality B M hm s d ns nd);split.
     - intros h no;apply h;intros[w [ew next]].
       exact(RelativeCardOrdinalTests.successors B M hm e w s d step next
          (RelativeCardOrdinalTests.empty_equal B M hm e w zero ew)no).
     - intro same;apply RelativeR.unit;exists e;split;[exact zero|]. intro x.
       rewrite <-(RelativeHLogic.mem_congr B M hm x x s d(refl x)same);apply step. }
   split;intros h deny;apply(RelativeCardOrdinals.successor_core B M hm e ne);intros[s [next ns]].
   + exact((proj1(case s next ns)h)deny).
   + exact((proj2(case s next ns)h)deny).
 - assert(prod:GraphIteration.operation B M false a e e).
   { intro z;split;[intros ze no;exact(zero z ze)|intros rect no;apply rect;intros[x[y[_[ye _]]]];exact(zero y ye)]. }
   rewrite(GraphIteration.read_value B M hm false a e d e(full _ ne)(full _ nd)prod).
   rewrite(RelativeCardOrdinalTests.equality B M hm e d ne nd);split.
   + apply RelativeCardOrdinalTests.empty_equal;assumption.
   + intros same x xd;exact(zero x(proj2(RelativeHLogic.mem_congr B M hm x x e d(refl x)same)xd)).
Qed.
Lemma transitive a b c (nc:N c)(ab:ord a b)(bc:ord b c):ord a c.
Proof.
 intro deny;apply ab;intros [mem|eq].
 - apply deny;left;exact(RelativeCardOrdinalTests.member_of_segment B M hm a b c nc mem bc).
 - apply bc;intros [mem|eq'];apply deny.
   + left;exact(proj2(RelativeHLogic.mem_congr B M hm a b c c eq(refl c))mem).
   + right;exact(RelativeDomain.trans B M hm a b c eq eq').
Qed.
Variables l r:hs_carrier M.
Variables (cl:RelativeCardCore.core B M l)(cr:RelativeCardCore.core B M r)
 (apart:E l r->B).
Variable addition:forall x y z,N x->N y->N z->
 (RelativeSumMargin.addition B M x y z <-> RelativeCardReadAtoms.binary_result B M l r 0 x y z).
Theorem agrees power a n cap (na:N a)(nn:N n)(nc:N cap)
 (bounds:Provable TH hfg_add_bounds_statement)
 (zero:Provable TH(GraphRecursions.zero_law power))(step:Provable TH(GraphRecursions.step_law power)):
 graph power a n cap <-> val power a n cap.
Proof.
 assert(all:forall i,N i ->reads(ext i(env power a cap))(test power)).
 { apply(RelativeCardSchemeCut.nat_induction B M hm (test power)(env power a cap)).
   - destruct power;[apply hfg_exp_comparison_language|apply hfg_mul_comparison_language].
   - intros e ne empty;apply spec;intros d low.
     rewrite(GraphRecursions.zero_row B M hm power a e d zero na empty).
     apply empty_step;[exact ne|exact(RelativeCardOrdinalWitness.segment_natural B M hm d cap nc low)|exact empty].
   - intros i s ni ns next prev;apply spec;intros d low.
     pose proof(RelativeCardOrdinalWitness.segment_natural B M hm d cap nc low)as nd.
     rewrite(GraphRecursions.step_row B M hm power a i s d step next),
       (GraphIteration.succession B M hm l r cl cr apart power a i s d (full a na)ni ns nd next).
     apply RelativeR.congr;split.
     + intros[y [gy sum]];destruct(GraphRecursions.bounded_predecessor B M hm bounds _ _ _ nd sum)as[ny yd].
       assert(no:N(GraphIteration.other M power y a))by(destruct power;assumption).
       exists y;split;[exact ny|split;[exact yd|split]].
       * exact(proj1(proj1(spec power a cap i)prev y (transitive y d cap nc yd low))gy).
       * exact(proj1(addition y _ d ny no nd)sum).
     + intros[y [ny [yd [vy sum]]]];assert(no:N(GraphIteration.other M power y a))by(destruct power;assumption).
       exists y;split.
       * exact(proj2(proj1(spec power a cap i)prev y (transitive y d cap nc yd low))vy).
       * exact(proj2(addition y _ d ny no nd)sum). }
 apply(proj1(spec power a cap n)(all n nn) cap);apply RelativeR.unit;right;apply refl.
Qed.
End Objects.
Print Assumptions agrees.
