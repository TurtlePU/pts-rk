(** Install the seven arithmetic words in an arbitrary answer-relative
    cardinal model. The six pieces lie on S. Their three sums may lie outside S. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From Hw Require Import Theories Syntax Hilbert HSetoidSemantics EAInterpretation SuperexponentialCut
 SumInterpretation HFiniteMarginSemantics HOrdinalSuperexponential.
From Pi1Limits Require Import RelativeSumLocal.
From Pi1Limits Require RelativeDomain RelativeHLogic RelativeR RelativeRecovery RelativeCardCore
 RelativeCardCompose RelativeCardIdentity RelativeCardOrdinals RelativeCardZero RelativeCardTerms
 RelativeCardSchemeTerms RelativeCardSchemeTruth RelativeCardSchemeCut RelativeCardReadAtoms
 RelativeCardHilbert RelativeCardSourcePrefix RelativeCardSourceActual RelativeSumCone RelativeSumGuard SumArithmeticSeed.
Unset Implicit Arguments.
Section Objects.
Variable B:Prop.
Variable M:h_setoid_structure.
Variable hm:RelativeRecovery.laws B M.
Variables l r:hs_carrier M.
Local Abbreviation E:=(RelativeHLogic.eqv B M).
Local Abbreviation core:=(RelativeCardCore.core B M).
Local Abbreviation N:=(RelativeCardOrdinals.natural_core B M).
Local Abbreviation valid:=(RelativeCardSchemeTerms.valid B M).
Local Abbreviation holds:=(RelativeCardSchemeTruth.holds B M l r).
Local Abbreviation ext:=(hs_extend M).
Local Abbreviation repr:=(RelativeSumCone.represented B M l r).
Variables (cl:core l)(cr:core r)(apart:E l r->B).
Local Abbreviation refl:=(RelativeCardIdentity.reflexive B M hm).
Local Abbreviation sound:=(RelativeCardHilbert.sound B M hm l r cl cr apart).

Lemma rename p f v (ok:valid v):holds v(ren f p)<->holds(fun i=>v(f i))p.
Proof.
 apply(RelativeCardSchemeTruth.renaming B M hm l r cl cr apart);[exact ok|intro i;apply ok|intro i;apply refl,ok].
Qed.
Lemma on_cut v i (ok:valid v)(natural:N(v i)):holds v (SumArithmeticSeed.piece i).
Proof.
 unfold SumArithmeticSeed.piece.
 assert(agrees:forall u:nat,forall z,RelativeCardSchemeTerms.calc B M l r v (Var i) z->
    RelativeCardZero.equivalent B M z (v i)).
 { intros u z eq;change(E(v i)z)in eq.
   apply RelativeCardIdentity.from_equality;[exact hm| |exact(RelativeHLogic.sym B M hm _ _ eq)].
   apply(RelativeCardSchemeTerms.in_core B M hm l r cl cr v (Var i) z ok eq). }
 apply(proj2(RelativeSumGuard.at_term B M hm l r cl cr apart superexp_cut_formula
    (fun s=>superexp_cut_formula_subst s (Var 0)) v (fun _=>v i)(Var i) ok (fun _=>ok i) agrees)).
 exact(RelativeCardSchemeCut.single B M hm l r cl cr apart RelativeCardSourceActual.tower_certificates
   (fun _=>v i)(fun _=>ok i)natural).
Qed.
Lemma pair v i (ok:valid v)(source:repr(v(3+2*i))(v(4+2*i))(v i)):
 holds v (SumArithmeticSeed.sum_row i).
Proof.
 apply(proj2(RelativeCardReadAtoms.binary_at B M l r hm v 0 (3+2*i)(4+2*i)i)).
 intro deny;apply source;intros[p [cp [row same]]];apply deny;exists p;split;[exact row|].
 exact(RelativeCardCompose.inverse B M hm _ _ (ok i) cp same).
Qed.
Lemma equivalent v p q:holds v(Iff p q)->(holds v p<->holds v q).
Proof.
 change ((((holds v p->holds v q)->(holds v q->holds v p)->B)->B) -> (holds v p <-> holds v q)).
 intros both;split;intro yes;apply RelativeCardSchemeTruth.stable;intro deny;apply both;auto.
Qed.
Lemma agree p v w (vv:valid v)(vw:valid w)(at_each:forall i,v i=w i):holds v p <-> holds w p.
Proof. split;apply(RelativeCardSourcePrefix.agree B M hm l r cl cr apart);auto. Qed.
Variable words:SumArithmeticSeed.proofs.
Definition layout (w v:hs_valuation M) i j k :=
 ext (w i)(ext (w j)(ext (w k)(ext (v(2*i))(ext (v(S(2*i)))
    (ext (v(2*j))(ext (v(S(2*j)))(ext(v(2*k))(ext (v(S(2*k))) (fun _=>l))))))))).
Theorem at_layout op i j k w v (cw:valid w)(cv:valid v)
 (deep:forall a, a=i \/ a=j \/ a=k -> N(v(2*a))/\N(v(S(2*a))))
 (sums:forall a, a=i \/ a=j \/ a=k -> repr(v(2*a))(v(S(2*a)))(w a)):
 holds w(ea_double_superexp_translation(atom op i j k)) <->
 holds v(ea_superexp_translation(sum_matrix(atom op i j k))).
Proof.
 pose(env:=layout w v i j k).
 assert(ce:valid env)by(intros[|[|[|[|[|[|[|[|[|u]]]]]]]]];unfold env,layout;first[apply cw|apply cv|exact cl]).
 assert(six:forall u,3<=u<9->holds env(SumArithmeticSeed.piece u)).
 { intros u hu;apply on_cut;[exact ce|].
   destruct(deep i ltac:(tauto)),(deep j ltac:(tauto)),(deep k ltac:(tauto)).
   destruct u as[|[|[|[|[|[|[|[|[|u]]]]]]]]];try lia;assumption. }
 assert(three:forall u,u<3->holds env(SumArithmeticSeed.sum_row u)).
 { intros u hu;apply pair;[exact ce|]. destruct u as[|[|[|u]]];try lia;
   unfold env,layout;cbn [hs_extend Nat.add Nat.mul];apply sums;tauto. }
 pose proof(sound _ (words op)(fun _=>l)(fun _=>cl)
   _ (ce 8) _ (ce 7) _ (ce 6) _ (ce 5) _ (ce 4) _ (ce 3) _ (ce 2) _ (ce 1) _ (ce 0)
   (six 3 ltac:(lia))(six 4 ltac:(lia))(six 5 ltac:(lia))(six 6 ltac:(lia))(six 7 ltac:(lia))(six 8 ltac:(lia))
   (three 0 ltac:(lia))(three 1 ltac:(lia))(three 2 ltac:(lia)))as law.
 apply(equivalent env)in law.
 rewrite !rename in law by exact ce.
 rewrite(pair_indices op i j k),(source_indices op i j k).
 rewrite !(ren_as_subst (index i j k)),!(ren_as_subst (dual(index i j k))),
   ea_double_superexp_translation_subst,ea_superexp_translation_subst,<- !ren_as_subst,!rename by assumption.
 change (holds(fun n=>w(index i j k n))(ea_double_superexp_translation(atom op 0 1 2)) <->
    holds(fun n=>v(dual(index i j k)n))(ea_superexp_translation(sum_matrix(atom op 0 1 2)))).
 transitivity(holds(fun n=>env(cap n))(ea_double_superexp_translation(atom op 0 1 2))).
 - apply agree;[intro n;apply cw|intro n;apply ce|intro n;destruct n as[|[|n]];reflexivity].
 - rewrite law. apply agree;[intro n;apply ce|intro n;apply cv|].
   intro n;unfold target,dual,cap,index.
   pose proof(Nat.mod_upper_bound n 2 ltac:(lia)).
   destruct(n/2)as[|[|u]];destruct(n mod 2)as[|[|t]];try lia;unfold env,layout;cbn [Nat.add Nat.mul hs_extend];try reflexivity.
   all:try (apply f_equal;lia).
   Show.
Qed.
End Objects.
Print Assumptions at_layout.
