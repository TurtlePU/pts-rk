(** The actual physical children of a recursively typed normal source
    inherit source judgments. At an application the price of its operand
    agrees across the physical rank observer and the original typing. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticCheckerProgram
 ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticPairDeductions ArithmeticCallSyntax ArithmeticFactTransport ArithmeticRankedRedexProgram ArithmeticRankedRedexCases
 ArithmeticRankStampShiftFrame ArithmeticRankedGradeFunctionality ArithmeticRankedCompactRows ArithmeticRankedOccurrenceInduction ArithmeticUniformRankedNodes ArithmeticUniformStampObservers
 ArithmeticSelectedStampWitness ArithmeticSelectedStampLeaves ArithmeticSelectedLambdaComparison ArithmeticOriginalApplicationOccurrences ArithmeticFusedSelectedApplication
 ArithmeticFusedSelectedQueryLambda ArithmeticFusedOccurrenceCopyHead ArithmeticFusedOccurrenceCopyRequests ArithmeticFusedOccurrenceCopyCanonicalQuery
 ArithmeticFusedOccurrenceCopyInduction ArithmeticFusedSelectedTypedMark ArithmeticFusedSelectedTypedMarkTable ArithmeticFusedSelectedTypedMarkView ArithmeticFusedSelectedTypedMarkActive
 ArithmeticSourceStageSelection ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticFusedSelectedTypedMarkNodes.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticSelectedStampWitness.ArithmeticSelectedStampWitness.
Local Abbreviation fs:=(nat->term). Local Abbreviation rn:=rename_term. Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation original:=ArithmeticOriginalApplicationOccurrences.origin. Local Abbreviation model:=ArithmeticFusedSelectedTypedMarkTable.model.
Local Abbreviation row:=ArithmeticFusedSelectedTypedMark.row. Local Abbreviation size:=ArithmeticFusedSelectedTypedMark.size. Local Abbreviation ready:=ArithmeticSelectedStampLeaves.ready.
Local Abbreviation app:=(binary TApp). Local Abbreviation pi:=(binary TPi). Local Abbreviation shape:=ArithmeticFusedOccurrenceCopyHead.shape.
Local Abbreviation bind:=ArithmeticRankedRedexProgram.binder_stamp. Local Abbreviation stamp:=ArithmeticRankedRedexProgram.app_stamp.
Local Abbreviation key:=ArithmeticFusedOccurrenceCopyRequests.key. Local Abbreviation canon:=ArithmeticFusedOccurrenceCopyCanonicalQuery.motive.
Local Abbreviation pars:=ArithmeticUniformRankedNodes.pars. Local Abbreviation rank:=ArithmeticRankedRedexCases.model_at. Local Abbreviation ent:=ArithmeticRankedRedexCases.entry.
Local Abbreviation src:=ArithmeticSelectedLambdaComparison.source. Local Abbreviation fields:=ArithmeticFusedSelectedTypedMarkActive.fields.
Local Abbreviation active:=ArithmeticFusedSelectedTypedMarkActive.active. Local Abbreviation pack:=ArithmeticFusedOccurrenceCopyInduction.pack.
Definition locals X Z n t l:=active(pack 2(fun _=>Zero)(fields X Z))n t l.
Lemma locals_ren X Z n t l f:rename_formula f(locals X Z n t l)=locals(ren f X)(rn f Z)(rn f n)(rn f t)(rn f l).
Proof. unfold locals;rewrite ArithmeticFusedSelectedTypedMarkActive.active_ren.
 unfold active,pack,rr,fields;cbn [Nat.add Nat.ltb Nat.leb];rewrite ArithmeticFusedSelectedTypedMark.size_ren;reflexivity. Qed.
Definition seed G Q X Z p:=forall K f n D a x T o,mv G K f->derives K(original(ren f X)n D a x T o)->
 derives K(row(ren f X)(rn f Z)n D a(pi(o 0)(o 1))(o 10))->derives K(Not(shape true a))->
 derives K(Le n(ArithmeticUniformStampObservers.rank_size(rr f p)))->derives K(Le a(ArithmeticUniformStampObservers.rank_size(rr f p)))->
 derives K(Le(o 10)(ArithmeticUniformStampObservers.rank_size(rr f p)))->derives K(key(canon Q)true(rr f p)n a(o 10)(o 3)(o 5)).
Definition lift G Q X Z p K f(m:mv G K f)(H:seed G Q X Z p):seed K Q(ren f X)(rn f Z)(rr f p).
Proof.
 intros J g n D a x T o more orig own neutral en ea el;rewrite ren_comp in orig,own;rewrite rename_term_comp in own.
 pose(fg:=fun j=>g(f j)).
 assert(er:ArithmeticUniformStampObservers.rank_size(rr g(rr f p))=ArithmeticUniformStampObservers.rank_size(rr fg p)).
 { unfold ArithmeticUniformStampObservers.rank_size,rr,fg;rewrite !rename_term_comp;reflexivity. }
 rewrite er in en,ea,el;pose(OK:=H J fg n D a x T o(ArithmeticSourceStageSelection.compose G K J f g m more)orig own neutral en ea el).
 unfold key;rewrite(ArithmeticRankedOccurrenceInduction.test_ext _ (rr g(rr f p))(rr fg p));[exact OK|intro q;unfold rr,fg;apply rename_term_comp].
Qed.
Definition kids X Z (b:bool)(n t u l r:term):=And(locals X Z n t l)(locals X Z(if b then Succ n else n)u r).
Lemma kids_ren X Z b n t u l r f:rename_formula f(kids X Z b n t u l r)=kids(ren f X)(rn f Z)b(rn f n)(rn f t)(rn f u)(rn f l)(rn f r).
Proof. unfold kids;cbn [rename_formula];rewrite !locals_ren;destruct b;reflexivity. Qed.
Definition arms G X Z n D a T l m E b U r actualL actualR (bit:bool)
 (en:m=(if bit then Succ n else n))(L:derives G(row X Z n D a T l))(R:derives G(row X Z m E b U r))
 (left:derives G(Eq l actualL))(right:derives G(Eq r actualR)):derives G(kids X Z bit n a b actualL actualR).
Proof.
 subst m;apply and_intro;unfold locals;eapply ArithmeticFusedSelectedTypedMarkActive.activated;
 [eapply ArithmeticFactTransport.transport;[|exact L]|eapply ArithmeticFactTransport.transport;[|exact R]];repeat first[split|apply eq_reflexivity|exact tt|assumption].
Qed.
Theorem binder G X Z (bit:bool)n D a b T cv i l r (M:derives G(model X Z))(R:derives G(row X Z n D(binary(if bit then TLam else TPi)a b)T(bind cv i l r))):
 derives G(kids X Z true n a b l r).
Proof.
 eapply ArithmeticFusedSelectedTypedMarkView.binder;[exact M|exact R|];intros K f s j v U al bl mv0 eq _ _ L R0.
 rewrite kids_ren;unfold bind in eq;rewrite !ArithmeticCallSyntax.pair_rename in eq;pose(labels:=ArithmeticPairDeductions.second _ _ _ _ _ eq).
 eapply arms;[reflexivity|exact L|exact R0|apply symmetry;eapply ArithmeticPairDeductions.first;exact labels|apply symmetry;eapply ArithmeticPairDeductions.second;exact labels].
Qed.
Definition application G Q X Z p n D f x T l r i j cap h g h0 (M:derives G(ready X))(S:derives G(model X Z))(P:derives G(rank(pars p)))
 (H:derives G(row X Z n D(app f x)T(stamp j l r)))(physical:derives G(ent(pars p)cap n x r i h))(operator:derives G(ent(pars p)cap n f l g h0))(get:seed G Q X Z p):
 derives G(And(kids X Z false n f x l r)(key(canon Q)true p n f l i j)).
Proof.
 eapply ArithmeticFusedSelectedTypedMarkView.application;[exact S|exact H|];intros K g0 o mv0 eq orig L R.
 change(derives K(And(rename_formula g0(kids X Z false n f x l r))(rename_formula g0(ArithmeticRankedOccurrenceInduction.test(canon Q)p Zero n f l i j))));rewrite kids_ren,ArithmeticRankedOccurrenceInduction.test_rename;unfold stamp in eq;rewrite !ArithmeticCallSyntax.pair_rename in eq.
 pose(labels:=ArithmeticPairDeductions.second _ _ _ _ _ eq);pose(left:=symmetry _ _ _ (ArithmeticPairDeductions.first _ _ _ _ _ labels));pose(right:=symmetry _ _ _ (ArithmeticPairDeductions.second _ _ _ _ _ labels)).
 apply and_intro;[eapply arms;[reflexivity|exact L|exact R|exact left|exact right]|].
 pose proof(mv0 _ M)as mx;rewrite ArithmeticSelectedStampLeaves.ready_ren in mx;pose(Y:=ren g0 X).
 pose proof(mv0 _ operator)as fn;unfold ent in fn;cbn [pars]in fn;rewrite ArithmeticRankedRedexProgram.fact_rename,ArithmeticUniformStampObservers.rank_ren in fn.
 assert(cast:derives K(ent(pars(rr g0 p))(rn g0 cap)(rn g0 n)(rn g0 f)(o 10)(rn g0 g)(rn g0 h0))).
 { eapply ArithmeticFactTransport.transport;[|exact fn];repeat first[split|exact tt|apply eq_reflexivity|apply symmetry;exact left]. }
 pose(bounded:=fun d=>ArithmeticRankedCompactRows.field _ _ _ _ _ _ _ _ d cast).
 pose(req:=get K g0(rn g0 n)(rn g0 D)(rn g0 f)(rn g0 x)(rn g0 T)o mv0 orig L(ArithmeticFusedSelectedQueryLambda.neutral _ _ _ _ _ _ _ _ mx orig)(bounded 1)(bounded 2)(bounded 3)).
 eapply(ArithmeticFusedOccurrenceCopyRequests.move_key K(canon Q)true(rr g0 p)(rn g0 n)(rn g0 f)(o 10)(o 3)(o 5)(rn g0 f)(rn g0 l)(rn g0 i)(rn g0 j));[apply eq_reflexivity|exact left| |apply symmetry;eapply ArithmeticPairDeductions.first;exact eq|exact req].
 pose(mark:=and_right _ _ _ (and_right _ _ _ orig));pose(v:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ mark))).
 pose proof(mv0 _ physical)as now;unfold ent in now;cbn [pars]in now;rewrite ArithmeticRankedRedexProgram.fact_rename,ArithmeticUniformStampObservers.rank_ren in now.
 pose proof(mv0 _ P)as pm;unfold rank in pm;cbn [pars]in pm;rewrite ArithmeticRankedRedexProgram.model_rename,ArithmeticUniformStampObservers.rank_ren in pm.
 eapply(ArithmeticRankedGradeFunctionality.unique K(src Y)(pars(rr g0 p))Zero(rn g0 n)(rn g0 cap)(rn g0 n)(rn g0 x)(o 12)(o 3)(o 13)(rn g0 i)(rn g0 h)).
 - unfold rank,src;eapply and_left;eapply and_right;exact mx.
 - exact pm.
 - eapply and_left;eapply and_right;eapply and_left;exact v.
 - eapply ArithmeticFactTransport.transport;[|exact now];repeat first[split|exact tt|apply eq_reflexivity|apply symmetry;exact right].
Qed.
End ArithmeticFusedSelectedTypedMarkNodes.
Print Assumptions ArithmeticFusedSelectedTypedMarkNodes.application.
