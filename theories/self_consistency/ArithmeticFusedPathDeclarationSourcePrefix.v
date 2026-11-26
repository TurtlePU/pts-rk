(** The physical source context includes the captured declaration itself
    and every retained declaration above it. Each source extension is
    certified by its actual well-formedness row in the source checker. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax
 ArithmeticHereditaryNormalSyntax ArithmeticTypedSourcePackets ArithmeticTypedSourceLeafPackets ArithmeticTypedSourceTransfer ArithmeticTypingContext ArithmeticTypingOffsetParameters
 ArithmeticTypingOffsetSetup ArithmeticTypingOffsetModels ArithmeticTypingOffsetCarrier ArithmeticSelectedDeclarationTransport ArithmeticFixedOriginInterpretation ArithmeticTypedOffsetPrefix
 ArithmeticOffsetSubstitutionSetup ArithmeticProjectedBinderOffsets ArithmeticProjectedBinderWeakening ArithmeticProjectedBinderBudget ArithmeticFusedSymbolicOffsetRoot
 ArithmeticFusedSymbolicOffsetSite ArithmeticFusedSymbolicOffsetDeclaration ArithmeticFusedSymbolicFreshLookup ArithmeticFusedPathDeclarationSelected ArithmeticFusedSymbolicVariableDepth
 ArithmeticFusedSymbolicSiteGraph ArithmeticFusedSymbolicPathInvariant ArithmeticFusedSymbolicPathPrices ArithmeticFusedSymbolicVectorClock ArithmeticFusedSymbolicOffsetTemplate
 ArithmeticParallelPassObservation ArithmeticClauseRenaming ArithmeticTermTowerBounds ArithmeticDiscreteOrder ArithmeticAdditionCancellation ArithmeticCallBounds
 ArithmeticFusedSymbolicTargetWindow ArithmeticFusedSymbolicSiteStep ArithmeticBinaryConstructors ArithmeticFactTransport ArithmeticClauseFormula.
Module ArithmeticFusedPathDeclarationSourcePrefix.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticClauseFormula.ArithmeticClauseFormula.
Module O:=ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Module U:=ArithmeticOffsetSubstitutionSetup.ArithmeticOffsetSubstitutionSetup.
Local Abbreviation rn:=rename_term. Local Abbreviation ren:=ArithmeticParallelPassObservation.ren. Local Abbreviation ext:=(binary GExtend). Local Abbreviation srt:=(unary TSort).
Local Abbreviation cfg:=ArithmeticFusedSymbolicOffsetSite.config. Local Abbreviation ow:=ArithmeticTypingOffsetSetup.conditions.
Local Abbreviation src:=ArithmeticSelectedDeclarationTransport.source. Local Abbreviation dst F:=(ArithmeticFusedSymbolicOffsetRoot.target F Zero Zero).
Local Abbreviation pre:=ArithmeticTypedOffsetPrefix.state. Local Abbreviation seed:=ArithmeticFixedOriginInterpretation.seed.
Local Abbreviation path:=ArithmeticFusedSymbolicSiteGraph.path. Local Abbreviation vertex:=ArithmeticFusedSymbolicSiteGraph.vertex.
Local Abbreviation frame:=ArithmeticParallelPassObservation.frame. Local Abbreviation sub:=O.substitutions. Local Abbreviation depth:=ArithmeticFusedSymbolicVariableDepth.depth.
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation typed:=ArithmeticProjectedBinderWeakening.typed.
Local Abbreviation num:=ArithmeticTypedSourcePackets.nat_value. Local Abbreviation wf:=ArithmeticTypedSourceLeafPackets.wf.
Local Abbreviation slots:=ArithmeticFusedSymbolicPathPrices.slots. Local Abbreviation val:=ArithmeticFusedSymbolicVectorClock.value.
Local Ltac field h:=first [exact h|exact (and_left _ _ _ h)|let z:=constr:(and_right _ _ _ h) in field z].
Local Ltac eqs:=repeat first [split|exact tt|apply eq_reflexivity|assumption].

Definition includes G F (m:derives G(ow F)):derives G(ArithmeticTypedSourceTransfer.includes(src F)(dst F)).
Proof. pose(st:=ArithmeticTypingOffsetModels.source_target_bound _ _ m).
 apply and_intro;[apply and_intro;[exact (ArithmeticTypingOffsetSetup.source_original _ _ m)|exact (ArithmeticTypingOffsetSetup.source_auxiliary _ _ m)]|
 apply and_intro;[apply and_intro;[exact (ArithmeticTypingOffsetModels.target_original _ _ m)|exact (ArithmeticTypingOffsetSetup.target_auxiliary _ _ m)]|
 apply and_intro;[exact st|exact (transitive _ _ _ _ st (ArithmeticTypingOffsetSetup.original_auxiliary_capacity _ _ m))]]]. Qed.
Definition room G Q F T A budget r C (ready:derives G(cfg Q F T A budget r))(small:derives G(Le C(normal_bound Q))):derives G(Le C(seed F)).
Proof. pose(i:=ArithmeticFusedSymbolicFreshLookup.source_model _ _ _ _ _ _ _ ready).
 eapply transitive;[exact small|eapply transitive;[exact (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ i)))|eapply transitive;[|apply ArithmeticAdditionCancellation.extend_right]]].
 apply ArithmeticTypingOffsetModels.source_scope_bound;field (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ ready))). Qed.
Definition extend G Q F T A budget r j n C a c cv (ready:derives G(cfg Q F T A budget r))(age:derives G(depth(r 0)j n))
 (fit:derives G(Le(Succ j)(U.source_bound(sub F))))(size:derives G(Le(ext C a)(seed F)))(old:derives G(pre F(r 0)(r 1)j C))
 (annot:derives G(typed(src F)n C a(srt c)))(grade:derives G(num(src F)c cv)):derives G(pre F(r 0)(r 1)(Succ j)(ext C a)).
Proof.
 pose(m:=and_left _ _ _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ ready)))).
 pose(origin:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ ready))))).
 pose(ctx:=ArithmeticTypingOffsetCarrier.typed_context G F(r 0)(r 1)(r 2)(r 3)m (and_left _ _ _ (and_left _ _ _ origin))).
 pose(i:=includes _ _ m).
 pose(s:=ArithmeticTypingOffsetCarrier.typed_subject G F n C a(srt c)m (and_left _ _ _ annot)).
 pose(e:=symmetry _ _ _ age).
 eapply (ArithmeticTypedOffsetPrefix.extension G F(r 0)(r 1)j C a c cv(O.scope_bound F)(O.scope_table F));
 [exact m|exact fit|exact ctx|exact old|exact (ArithmeticTypingOffsetModels.scope_original _ _ m)|exact (ArithmeticTypingOffsetModels.scope_context_bound _ _ m)|
 eapply ArithmeticFactTransport.transport;[|exact s];eqs|
 eapply ArithmeticFactTransport.transport;[|exact (ArithmeticTypedSourceTransfer.auxiliary _ _ _ ArithmeticNormalizedProgram.Typing _ i (and_left _ _ _ annot))];eqs|
 eapply ArithmeticFactTransport.transport;[|exact (ArithmeticTypedSourceTransfer.auxiliary _ _ _ ArithmeticNormalizedProgram.Normal _ i (and_right _ _ _ annot))];eqs|
 exact (ArithmeticTypedSourceTransfer.numeric _ _ _ Natural _ i grade)|exact size].
Qed.
Definition initial G Q F T A budget r (ready:derives G(cfg Q F T A budget r))(size:derives G(Le(ext(r 1)(r 3))(normal_bound Q))):
 derives G(pre F(r 0)(r 1)(Succ Zero)(ext(r 1)(r 3))).
Proof.
 pose(m:=and_left _ _ _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ ready)))).
 pose(origin:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ ready))))).
 pose(pr:=and_left _ _ _ (ArithmeticProjectedBinderOffsets.initial _ _ _ _ _ _ _ _ m origin)).
 eapply (extend G Q F T A budget r Zero(r 0)(r 1)(r 3)(r 7)(r 8));[exact ready|apply arithmetic,addition_zero|
 apply ArithmeticCallBounds.forget_successor;exact (ArithmeticFusedPathDeclarationSelected.source_room _ _ _ _ _ _ _ Zero ready(zero _ _))|
 exact (room _ _ _ _ _ _ _ _ ready size)|exact pr|exact (and_left _ _ _ (and_right _ _ _ origin))|exact (and_right _ _ _ (and_right _ _ _ origin))].
Qed.

Definition moved G F n C j E k D (cut:derives G(Eq j k))(ctx:derives G(Eq E D))(old:derives G(pre F n C j E)):derives G(pre F n C k D).
Proof.
 pose proof(eq_subst G j k (pre(O.rename_parameters S F)(shift_term n)(shift_term C)(Var 0)(shift_term E)))as c;unfold inst in c;
 rewrite !ArithmeticTypedOffsetPrefix.state_subst,!O.parameters_inst,!ArithmeticEquality.instantiate_shift_term in c.
 pose proof(eq_subst G E D (pre(O.rename_parameters S F)(shift_term n)(shift_term C)(shift_term k)(Var 0)))as e;unfold inst in e;
 rewrite !ArithmeticTypedOffsetPrefix.state_subst,!O.parameters_inst,!ArithmeticEquality.instantiate_shift_term in e;exact (e ctx(c cut old)). Qed.
Definition state F n D j C k:=And(depth n j k)(pre F n D(Succ j)C).
Definition template QF n D:=state(O.up_parameters 18 QF)(up 18 n)(up 18 D)(Var 3)(Var 2)(Var 1).
Lemma eval F n C f D s:val 18(template F n C)(ren f Var)(slots D s)=state(O.rename_parameters f F)(rn f n)(rn f C)(s 2)(s 1)(s 0).
Proof. unfold val,template,state,depth;cbn [subst_formula];rewrite ArithmeticTypedOffsetPrefix.state_subst,ArithmeticFusedSymbolicOffsetTemplate.offset,
 !ArithmeticFusedSymbolicOffsetTemplate.tail;cbn [subst_term];rewrite ArithmeticFusedSymbolicOffsetTemplate.tail;reflexivity. Qed.
Lemma eval0 F n C D s:val 18(template F n C)Var(slots D s)=state F n C(s 2)(s 1)(s 0).
Proof. pose proof(eval F n C(fun i=>i)D s)as h.
 assert(e:O.rename_parameters(fun i=>i)F=F)by (unfold O.rename_parameters;rewrite <-(O.map_parameters_identity F) at 2;apply O.map_parameters_ext,ArithmeticClauseRenaming.term_identity).
 rewrite e,!ArithmeticClauseRenaming.term_identity in h;exact h. Qed.
Theorem travel G Q F T A budget r p q root D0 s D (ready:derives G(cfg Q F T A budget r))(root_depth:derives G(depth(r 0)(root 2)(root 0)))
 (root_cut:derives G(Eq(root 2)Zero))(root_ctx:derives G(Eq(root 1)(ext(r 1)(r 3))))(root_size:derives G(Le(root 1)(normal_bound Q)))
 (hit:derives G(path Q p q(vertex root D0)s D)):derives G(state F(r 0)(r 1)(s 2)(s 1)(s 0)).
Proof.
 rewrite <-(eval0 F(r 0)(r 1)D s);eapply (ArithmeticFusedSymbolicPathInvariant.travel G Q p q root D0 s D(template F(r 0)(r 1))Var).
 - apply bounded_and;[constructor|apply ArithmeticTypedOffsetPrefix.state_bounded].
 - rewrite eval0;apply and_intro;[exact root_depth|eapply (moved G F(r 0)(r 1)(Succ Zero)(ext(r 1)(r 3)));[apply successor,symmetry;exact root_cut|apply symmetry;exact root_ctx|
   eapply initial;[exact ready|eapply left_equality;[exact root_ctx|exact root_size]]]].
 - exact hit.
 - intros J f z E a v go old ed before;rewrite eval in before|-*.
   pose(P:=rename_parameters f Q). pose(H:=O.rename_parameters f F). pose(link:=and_right _ _ _ ed).
   pose proof(go _ ready)as rr;rewrite ArithmeticFusedSymbolicOffsetSite.config_ren in rr.
   assert(jj:derives J(Eq(v 2)(Succ(z 2))))by field link. assert(ee:derives J(Eq(v 1)(ext(z 1)a)))by field link.
   assert(nn:derives J(Eq(v 0)(Succ(z 0))))by field link.
   pose(age:=and_left _ _ _ before). apply and_intro;[exact (ArithmeticFusedSymbolicVariableDepth.lift _ _ _ _ _ _ age jj nn)|].
   eapply (moved J H(rn f(r 0))(rn f(r 1))(Succ(Succ(z 2)))(ext(z 1)a));[apply successor,symmetry;exact jj|apply symmetry;exact ee|].
   pose(src:=and_left _ _ _ (and_left _ _ _ (and_left _ _ _ (and_right _ _ _ (and_left _ _ _ ed))))).
   pose(w:=ArithmeticTypingContext.typing_context _ _ _ _ _ _ _ _ _ (normal_model _ _ (and_left _ _ _ rr))src).
   assert(cw:derives J(wf P(Succ(Succ(z 0)))(ext(z 1)a)))by (eapply ArithmeticFactTransport.transport;[|exact w];repeat first [split|exact tt|apply eq_reflexivity|exact ee|apply successor;exact nn]).
   pose(small:=ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Typing)[Succ(v 0);v 1;v 4;v 5]1 src)).
   assert(size:derives J(Le(ext(z 1)a)(seed H)))by (eapply (room _ _ _ _ _ _ _ _ rr);eapply left_equality;[exact ee|exact small]).
   pose(subrow:=and_left _ _ _ (and_left _ _ _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ old)))))).
   pose(jb:=ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ Substitute[z 2;z 3;z 4;z 6]0 subrow)).
   pose(limit:=ArithmeticFusedPathDeclarationSelected.source_room _ _ _ _ _ _ _ _ rr jb).
   pose(age1:=ArithmeticFusedSymbolicVariableDepth.lift _ _ _ _ _ _ age(eq_reflexivity _ _)(eq_reflexivity _ _)).
   eapply (ArithmeticFusedSymbolicOffsetDeclaration.open0 J P(Succ(z 0))(z 1)a);[exact (and_left _ _ _ rr)|exact cw|].
   intros K g c cv move parent typ num0;rewrite ArithmeticTypedOffsetPrefix.state_rename;cbn [rename_term];rewrite ArithmeticBinaryConstructors.binary_rename.
   pose proof(move _ rr)as cc;rewrite ArithmeticFusedSymbolicOffsetSite.config_ren in cc.
   pose(i:=ArithmeticFusedSymbolicFreshLookup.source_model _ _ _ _ _ _ _ cc).
   pose proof(move _ (and_right _ _ _ before))as pr;rewrite ArithmeticTypedOffsetPrefix.state_rename in pr.
   pose proof(move _ size)as sz;cbn [rename_formula] in sz;rewrite ArithmeticBinaryConstructors.binary_rename in sz.
   eapply (extend K (rename_parameters g P)(O.rename_parameters g H)(rn g(rn f T))(rn g(rn f A))(rn g(rn f budget))(ren g(ren f r))
    (Succ(rn g(z 2)))(Succ(rn g(z 0)))(rn g(z 1))(rn g a)c cv);
   [exact cc|exact (move _ age1)|exact (move _ limit)|exact sz|exact pr|
    apply and_intro;[exact (ArithmeticTypedSourceTransfer.auxiliary _ _ _ ArithmeticNormalizedProgram.Typing _ i (and_left _ _ _ typ))|
     exact (ArithmeticTypedSourceTransfer.auxiliary _ _ _ ArithmeticNormalizedProgram.Normal _ i (and_right _ _ _ typ))]|
    exact (ArithmeticTypedSourceTransfer.numeric _ _ _ Natural _ i num0)].
Qed.
End ArithmeticFusedPathDeclarationSourcePrefix.
Print Assumptions ArithmeticFusedPathDeclarationSourcePrefix.travel.
