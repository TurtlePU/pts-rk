(** The finite map sending the one fresh point to its replacement fixes
    every member of the old set. Its graph is a diagonal with one edge. *)
From Hw Require Import Theories Syntax HOrdinalGraphs HSetoidSemantics HSetoidFiniteSets HSetoidCardinalRelations.
From Pi1Limits Require RelativeDomain RelativeHLogic RelativeR RelativeRecovery RelativeCardSets RelativeCardOrdinals
 RelativeCardCore RelativeCardPairs RelativeCardIdentity RelativeCardTerms RelativeCardZero RelativeCardAdjoin
 RelativeCardInduction.
Unset Implicit Arguments.
Section Objects.
Variable B:Prop.
Variable M:h_setoid_structure.
Variable hm:RelativeRecovery.laws B M.
Local Abbreviation J := (RelativeR.J B).
Local Abbreviation E := (RelativeHLogic.eqv B M).
Local Abbreviation R := (RelativeHLogic.member B M).
Local Abbreviation core := (RelativeCardCore.core B M).
Local Abbreviation opair := (RelativeCardPairs.opair B M).
Local Abbreviation pair := (RelativeCardPairs.pair B M).
Local Abbreviation join := (RelativeCardAdjoin.join B M).
Local Abbreviation refl := (RelativeHLogic.refl B M hm).
Local Abbreviation sym := (RelativeHLogic.sym B M hm).
Local Abbreviation trans := (RelativeDomain.trans B M hm).
Local Abbreviation eqmem := (RelativeCardOrdinals.transfer B M hm).
Local Abbreviation equiv := (RelativeCardZero.equivalent B M).
Local Abbreviation edge := (RelativeCardIdentity.edge B M).
Local Abbreviation diag := (RelativeCardIdentity.diagonal B M).
Local Abbreviation suc := (RelativeCardOrdinals.successor B M).

Definition first a p := forall t,R t p -> R a t.
Lemma first_iff a b p (pr:opair a b p) z : first z p <-> E z a.
Proof.
 split.
 - intros all no. apply pr;intros[s [d [[ss _] shell]]].
   apply(proj1(ss z)(all s (proj2(shell s)(RelativeR.unit _ _ (or_introl(refl s)))))).
   intros[h|h];exact(h no).
 - intros za t tp no. apply pr;intros[s [d [[ss dd] shell]]].
   apply(proj1(shell t)tp);intros[ts|td].
   + apply (proj2(RelativeHLogic.mem_congr B M hm z z t s (refl z) ts)).
     * apply ss,RelativeR.unit;now left.
     * exact no.
   + apply (proj2(RelativeHLogic.mem_congr B M hm z z t d (refl z) td)).
     * apply dd,RelativeR.unit;now left.
     * exact no.
Qed.
Definition support z p := J(exists t,R t p /\ R z t).
Lemma support_iff a b p (pr:opair a b p) z : support z p <-> J(E z a \/ E z b).
Proof.
 split;intros old no;apply pr;intros[s [d [[ss dd] shell]]].
 - apply old;intros[t [tp zt]]. apply(proj1(shell t)tp);intros[ts|td].
   + apply(proj1(ss z)(proj1(RelativeHLogic.mem_congr B M hm z z t s (refl z) ts)zt)).
     intros[h|h];apply no;now left.
   + exact(proj1(dd z)(proj1(RelativeHLogic.mem_congr B M hm z z t d (refl z) td)zt)no).
 - apply no;exists d;split;[apply shell,RelativeR.unit;right;apply refl|apply dd,old].
Qed.
Theorem coordinates a b c d p (ab:opair a b p)(cd:opair c d p) : E a c /\ E b d.
Proof.
 assert(ac:E a c)by(apply(proj1(first_iff c d p cd a)),(proj2(first_iff a b p ab a)),refl).
 split;[exact ac|]. intro no.
 apply (proj1(support_iff c d p cd b));[apply(proj2(support_iff a b p ab b)),RelativeR.unit;right;apply refl|].
 intros[bc|bd];[|exact(bd no)].
 apply (proj1(support_iff a b p ab d));[apply(proj2(support_iff c d p cd d)),RelativeR.unit;right;apply refl|].
 intros[da|db];[exact(trans b c d bc (trans c a d (sym a c ac)(sym d a da))no)|exact(sym d b db no)].
Qed.
Lemma move_pair a b p a' b' p' (ea:E a a')(eb:E b b')(ep:E p p') :
 opair a b p -> opair a' b' p'.
Proof.
 pose(env:=fun i=>match i with 0=>a|1=>b|_=>p end).
 pose(out:=fun i=>match i with 0=>a'|1=>b'|_=>p' end).
 pose(q:=h_opair_formula (Var 0)(Var 1)(Var 2)).
 intro h. apply(proj1(RelativeCardPairs.ordered_read B M out (Var 0)(Var 1)(Var 2))).
 apply(proj1(RelativeDomain.proper B M hm q env out ltac:(intros [|[|i]];assumption))).
 exact(proj2(RelativeCardPairs.ordered_read B M env (Var 0)(Var 1)(Var 2))h).
Qed.

Definition mapping x u a b := J((R a x /\ E a b) \/ (E a x /\ E b u)).
Section Graph.
Variables x u h p f:hs_carrier M.
Hypotheses (cx:core x)(hu:forall t,R t h <-> diag x t)(point:opair x u p)(install:join h p f).
Lemma edge_view a b : edge f a b <-> mapping x u a b.
Proof.
 split;intros seen reject.
 - apply seen;intros[t [tf ab]]. apply(proj1(install t)tf);intros[th|tp].
   + apply(proj1(hu t)th);intros[i [ix ii]].
     destruct(coordinates a b i i t ab ii)as[ai bi]. apply reject;left;split.
     * exact(proj2(eqmem a i x ai)ix).
     * exact(trans a i b ai (sym b i bi)).
   + pose proof(move_pair a b t a b p (refl a)(refl b)tp ab)as real.
     apply reject;right;exact(coordinates a b x u p real point).
 - apply seen;intros[[ax ab]|[ax bu]].
   + apply(RelativeCardIdentity.identity_loop B M hm x h cx hu a ax);intros[t [th aa]].
     apply reject;exists t;split;[apply install,RelativeR.unit;now left|].
     exact(move_pair a a t a b t (refl a) ab (refl t) aa).
   + apply reject;exists p;split;[apply install,RelativeR.unit;right;apply refl|].
     exact(move_pair x u p a b p (sym a x ax)(sym b u bu)(refl p)point).
Qed.
End Graph.

Lemma join_member x u y (ad:join x u y) : R u y.
Proof. apply ad,RelativeR.unit;right;apply refl. Qed.
Lemma join_old x u y (ad:join x u y) a (ax:R a x) : R a y.
Proof. apply ad,RelativeR.unit;now left. Qed.
Lemma same_old x u y (ad:join x u y)(ux:R u x) : E x y.
Proof.
 apply RelativeCardSets.extensional;[exact hm|intro z;split;[exact(join_old x u y ad z)|]].
 intros zy no. apply(proj1(ad z)zy);intros[zx|zu];[exact(zx no)|exact(proj2(eqmem z u x zu)ux no)].
Qed.
Lemma map_unique x u (xx:R x x->B) a b c : mapping x u a b -> mapping x u a c -> E b c.
Proof.
 intros first' second no;apply first';intros[[ax ab]|[ax bu]];apply second;intros[[ax' ac]|[ax' cu]].
 - exact(trans b a c (sym a b ab) ac no).
 - exact(xx (proj1(eqmem a x x ax')ax)).
 - exact(xx (proj1(eqmem a x x ax)ax')).
 - exact(trans b u c bu (sym c u cu)no).
Qed.
Lemma map_injective x u (ux:R u x->B) a b c : mapping x u a c -> mapping x u b c -> E a b.
Proof.
 intros left right no;apply left;intros[[ax ac]|[ax cu]];apply right;intros[[bx bc]|[bx cu']].
 - exact(trans a c b ac (sym b c bc)no).
 - exact(ux (proj1(eqmem a u x (trans a c u ac cu'))ax)).
 - exact(ux (proj1(eqmem b u x (trans b c u bc cu))bx)).
 - exact(trans a x b ax (sym b x bx)no).
Qed.

Theorem fresh_bijection x u s y (cx:core x)(cu:core u)(ux:R u x->B)
 (sx:suc x s)(uy:join x u y) : equiv s y.
Proof.
 unfold RelativeCardZero.equivalent,hcs_equinumerous_template. apply RelativeHLogic.existential.
 intro no. apply(RelativeCardIdentity.identity_set B M hm x cx);intros[h [ch diagonal]].
 apply(RelativeCardPairs.ordered_exists B M hm x u cx cu);intros[p [cp pair_xu]].
 apply(RelativeCardAdjoin.join_exists B M hm h p ch cp);intros[f [_ install]].
 pose proof(edge_view x u h p f cx diagonal pair_xu install)as table.
 assert(xx:R x x->B)by(exact(RelativeCardInduction.founded_irreflexive B M hm x (RelativeCardInduction.all_founded B M hm x))).
 apply no;exists f. unfold hcs_bijection_template,hcs_function_template. rewrite !RelativeHLogic.conjunction.
 split;[split;[|split]|split].
 - intros t tf;apply RelativeHLogic.existential. intro fail.
   apply(proj1(install t)tf);intros[th|tp].
   + apply(proj1(diagonal t)th);intros[a [ax aa]]. apply fail;exists a;apply RelativeHLogic.conjunction;split.
     * apply sx,RelativeR.unit;now right.
     * apply RelativeHLogic.existential,RelativeR.unit;exists a;apply RelativeHLogic.conjunction;split.
       -- exact(join_old x u y uy a ax).
       -- apply RelativeCardPairs.ordered_read;exact aa.
   + apply fail;exists x;apply RelativeHLogic.conjunction;split;[exact(RelativeCardOrdinals.self_in_successor B M hm x s sx)|].
     apply RelativeHLogic.existential,RelativeR.unit;exists u;apply RelativeHLogic.conjunction;split;[exact(join_member x u y uy)|].
     apply RelativeCardPairs.ordered_read;exact(move_pair x u p x u t (refl x)(refl u)(sym t p tp)pair_xu).
 - intros a as';apply RelativeHLogic.existential;intro fail.
   apply(proj1(sx a)as');intros[ax|ax].
   + apply fail;exists u;apply RelativeHLogic.conjunction;split;[exact(join_member x u y uy)|].
     apply RelativeCardIdentity.edge_read;apply(proj2(table a u)),RelativeR.unit;right;split;[exact ax|apply refl].
   + apply fail;exists a;apply RelativeHLogic.conjunction;split;[exact(join_old x u y uy a ax)|].
     apply RelativeCardIdentity.edge_read;apply(proj2(table a a)),RelativeR.unit;left;split;[exact ax|apply refl].
 - intros a b c both. apply RelativeHLogic.conjunction in both as [ab ac].
   apply RelativeCardIdentity.edge_read in ab,ac. exact(map_unique x u xx a b c (proj1(table a b)ab)(proj1(table a c)ac)).
 - intros a b c both. apply RelativeHLogic.conjunction in both as [ac bc].
   apply RelativeCardIdentity.edge_read in ac,bc. exact(map_injective x u ux a b c (proj1(table a c)ac)(proj1(table b c)bc)).
 - intros b by'. apply RelativeHLogic.existential;intro fail.
   apply(proj1(uy b)by');intros[bx|bu].
   + apply fail;exists b;apply RelativeHLogic.conjunction;split;[apply sx,RelativeR.unit;now right|].
     apply RelativeCardIdentity.edge_read;apply(proj2(table b b)),RelativeR.unit;left;split;[exact bx|apply refl].
   + apply fail;exists x;apply RelativeHLogic.conjunction;split;[exact(RelativeCardOrdinals.self_in_successor B M hm x s sx)|].
     apply RelativeCardIdentity.edge_read;apply(proj2(table x b)),RelativeR.unit;right;split;[apply refl|exact bu].
Qed.
End Objects.
Print Assumptions coordinates.
Print Assumptions fresh_bijection.
