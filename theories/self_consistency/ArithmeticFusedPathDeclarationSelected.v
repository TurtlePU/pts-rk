(** At the deleted index, the source lookup is precisely the original
    operand classifier weakened once for the declaration and once for
    every retained binder. Each successor lookup exposes its own shift. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticCallBounds ArithmeticDiscreteOrder
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticClauseFormula ArithmeticBoundedQuantifierBlocks
 ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticUniversalBlocks
 ArithmeticHereditaryNormalSetup ArithmeticTypingOffsetParameters ArithmeticTypingOffsetModels ArithmeticTypingOffsetOrigin
 ArithmeticTypingOffsetSetup ArithmeticOffsetSubstitutionSetup ArithmeticOffsetSubstitutionCarrier ArithmeticFixedOriginOperations
 ArithmeticFusedSymbolicDeclarationExtension ArithmeticSelectedVariableClassifier ArithmeticFusedSymbolicFreshLookup
 ArithmeticFusedSymbolicOffsetSite ArithmeticFusedSymbolicSite ArithmeticFusedSymbolicSiteStep ArithmeticFusedSymbolicSiteGraph
 ArithmeticFusedSymbolicPathInvariant ArithmeticFusedSymbolicPathPrices ArithmeticFusedSymbolicOffsetTemplate
 ArithmeticFusedSymbolicVectorClock ArithmeticFusedSymbolicVectorEquality ArithmeticFusedSymbolicFreshClassifier ArithmeticParallelPassObservation
 ArithmeticProjectedBinderBudget ArithmeticTermTowerBounds ArithmeticSourceModelWitnesses ArithmeticOffsetShiftExtension
 ArithmeticOffsetShiftProgram ArithmeticClauseRenaming ArithmeticBinaryConstructors ArithmeticProjectedBinderOffsets.
Module ArithmeticFusedPathDeclarationSelected.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticClauseFormula.ArithmeticClauseFormula.
Module O:=ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Module U:=ArithmeticOffsetSubstitutionSetup.ArithmeticOffsetSubstitutionSetup.
Local Abbreviation rn:=rename_term. Local Abbreviation sn:=subst_term. Local Abbreviation ren:=ArithmeticParallelPassObservation.ren.
Local Abbreviation cfg:=ArithmeticFusedSymbolicOffsetSite.config. Local Abbreviation off:=ArithmeticTypingOffsetOrigin.offset.
Local Abbreviation sc:=ArithmeticTypingOffsetOrigin.type_scope. Local Abbreviation sub:=O.substitutions.
Local Abbreviation st:=ArithmeticFusedSymbolicSite.state. Local Abbreviation edge:=ArithmeticFusedSymbolicSiteStep.point.
Local Abbreviation path:=ArithmeticFusedSymbolicSiteGraph.path. Local Abbreviation vertex:=ArithmeticFusedSymbolicSiteGraph.vertex.
Local Abbreviation slots:=ArithmeticFusedSymbolicPathPrices.slots. Local Abbreviation val:=ArithmeticFusedSymbolicVectorClock.value.
Local Abbreviation assign:=ArithmeticFusedSymbolicVectorClock.assignment. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation ext:=(binary GExtend). Local Abbreviation get Q C i T:=(fact(syntax_table Q)(Succ(syntax_bound Q))Lookup[C;i;T]).
Local Ltac field h:=first [exact h|exact (and_left _ _ _ h)|let rest:=constr:(and_right _ _ _ h) in field rest].
Local Ltac eqs:=repeat first [split|exact tt|apply eq_reflexivity|assumption].

Definition point Q F a j C T:=Imp(get Q C j T)(off F Zero(Succ j)a T).
Definition tracked Q F a j C:=ArithmeticBoundedQuantifierBlocks.alls 1 (syntax_bound Q)
 (point (up_parameters 1 Q)(O.up_parameters 1 F)(up 1 a)(up 1 j)(up 1 C)(Var 0)).
Lemma point_ren Q F a j C T f:rename_formula f(point Q F a j C T)=
 point(rename_parameters f Q)(O.rename_parameters f F)(rn f a)(rn f j)(rn f C)(rn f T).
Proof. unfold point;cbn [rename_formula];rewrite fact_rename,ArithmeticTypingOffsetOrigin.offset_rename;reflexivity. Qed.
Lemma point_sub Q F a j C T f:subst_formula f(point Q F a j C T)=
 point(subst_parameters f Q)(O.subst_parameters f F)(sn f a)(sn f j)(sn f C)(sn f T).
Proof. unfold point;cbn [subst_formula];rewrite fact_subst,ArithmeticTypingOffsetOrigin.offset_subst;reflexivity. Qed.
Lemma tracked_ren Q F a j C f:rename_formula f(tracked Q F a j C)=tracked(rename_parameters f Q)(O.rename_parameters f F)(rn f a)(rn f j)(rn f C).
Proof. unfold tracked;rewrite ArithmeticBoundedClauseSyntax.all_block_rename,point_ren,up_parameters_rename,O.up_parameters_rename,!ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Lemma tracked_sub Q F a j C f:subst_formula f(tracked Q F a j C)=tracked(subst_parameters f Q)(O.subst_parameters f F)(sn f a)(sn f j)(sn f C).
Proof. unfold tracked;rewrite ArithmeticUniversalBlocks.block_subst,point_sub,up_parameters_subst,O.up_parameters_subst,!ArithmeticGroundHornSyntax.lifted_up;reflexivity. Qed.
Lemma bounded_tracked Q F a j C:bounded(tracked Q F a j C).
Proof. apply ArithmeticBoundedQuantifierBlocks.alls_bounded;apply bounded_imp;[apply fact_bounded|apply ArithmeticOffsetShiftProgram.fact_bounded]. Qed.
Definition at_lookup G Q F a j C T (old:derives G(tracked Q F a j C))(lk:derives G(get Q C j T)):derives G(off F Zero(Succ j)a T).
Proof.
 pose(v:=fun _:nat=>T).
 assert (fit:forall i,i<1->derives G(Le(v i)(syntax_bound Q))) by
 (intros;apply ArithmeticDiscreteOrder.reflects;exact (field_bound _ _ _ Lookup[C;j;T]2 lk)).
 pose proof(ArithmeticUniversalBlocks.assigned 1 G _ _ v fit old) as h.
 rewrite point_sub,parameters_assign,O.parameters_assign,!ArithmeticLocalAssignments.assign_up in h;exact (imp_elim _ _ _ h lk).
Qed.
Definition introduce G Q F a j C
 (go:forall J f T,mv G J f->derives J(get(rename_parameters f Q)(rn f C)(rn f j)T)->derives J(off(O.rename_parameters f F)Zero(Succ(rn f j))(rn f a)T)):
 derives G(tracked Q F a j C).
Proof. unfold tracked;apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro.
 eapply (go _ (fun i=>1+i)(Var 0));[intros X h;apply under,ArithmeticBoundedQuantifierBlocks.push;exact h|apply here]. Qed.
Definition transport G Q F a j C k E (jn:derives G(Eq j k))(ce:derives G(Eq C E))(old:derives G(tracked Q F a j C)):derives G(tracked Q F a k E).
Proof. apply introduce;intros J f T m lk.
 pose proof(m _ old) as src;rewrite tracked_ren in src.
 pose proof(m _ jn) as jj;pose proof(m _ ce) as cc;cbn [rename_formula] in jj,cc.
 assert (pre:derives J(get(rename_parameters f Q)(rn f C)(rn f j)T)).
 { eapply ArithmeticFactTransport.transport;[|exact lk];repeat first [split|exact tt|apply eq_reflexivity|apply symmetry;assumption]. }
 eapply ArithmeticFactTransport.transport;[|exact (at_lookup _ _ _ _ _ _ _ src pre)];repeat first [split|exact tt|apply eq_reflexivity|apply successor;exact jj].
Qed.
Definition scope_root G Q F T A budget r (ready:derives G(cfg Q F T A budget r)):derives G(sc F(r 0)(r 3)).
Proof.
 pose(m:=and_left _ _ _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ ready)))).
 pose(o:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ ready))))).
 exact (ArithmeticFixedOriginOperations.subject_scope G F (r 0)(r 1)(r 3)(unary TSort(r 7))m(and_left _ _ _ (and_left _ _ _ (and_right _ _ _ o)))).
Qed.
Definition source_room G Q F T A budget r j (ready:derives G(cfg Q F T A budget r))(small:derives G(Le j(syntax_bound Q))):
 derives G(Le(Succ(Succ j))(U.source_bound(sub F))).
Proof.
 pose(alloc:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ ready))).
 assert (fit:derives G(Le j budget)) by (eapply transitive;[exact small|field ready]).
 pose proof(ArithmeticTermTowerBounds.expression_bound (Succ(Succ(Var 0))) G (fun _=>j)budget ltac:(intros;exact fit)) as h.
 eapply transitive;[exact h|eapply transitive;[|eapply transitive;[field alloc|exact (ArithmeticTypingOffsetModels.source_input_bound _ _ (and_left _ _ _ alloc))]]].
 apply (ArithmeticTermTowerBounds.height_monotone _ 390);cbn;lia.
Qed.
Definition initial G Q F T A budget r D (ready:derives G(cfg Q F T A budget r)):derives G(tracked Q F(r 3)Zero(ext D(r 3))).
Proof.
 apply introduce;intros J f X m lk;rewrite ArithmeticBinaryConstructors.binary_rename in lk.
 pose proof(m _ ready) as rr;rewrite ArithmeticFusedSymbolicOffsetSite.config_ren in rr.
 pose(P:=rename_parameters f Q);pose(V:=O.rename_parameters f F);pose(o:=ren f r).
 pose(inc:=ArithmeticFusedSymbolicFreshLookup.source_model _ _ _ _ _ _ _ rr).
 pose(sh:=ArithmeticSelectedVariableClassifier.zero_shift _ _ _ _ _ _ (and_left _ _ _ (and_left _ _ _ inc))lk).
 pose(alloc:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ rr))). pose(mm:=and_left _ _ _ alloc).
 pose(fit:=source_room _ _ _ _ _ _ _ Zero rr (zero _ _)).
 eapply (ArithmeticOffsetShiftExtension.advance J (sub V)(o 0) Zero Zero(o 3)(o 3)X);
 [exact (ArithmeticTypingOffsetModels.substitution_conditions _ _ mm)|exact (ArithmeticCallBounds.forget_successor _ _ _ fit)|apply zero|
 exact (scope_root _ _ _ _ _ _ _ rr)|exact (ArithmeticFixedOriginOperations.zero_offset _ _ _ _ mm (scope_root _ _ _ _ _ _ _ rr))|
 exact (ArithmeticFusedSymbolicDeclarationExtension.raw_shift _ _ _ _ _ mm inc sh)].
Qed.
Definition step G Q F T A budget r j C a (ready:derives G(cfg Q F T A budget r))(small:derives G(Le j(syntax_bound Q)))
 (old:derives G(tracked Q F(r 3)j C)):derives G(tracked Q F(r 3)(Succ j)(ext C a)).
Proof.
 apply introduce;intros J f Y m lk;rewrite ArithmeticBinaryConstructors.binary_rename in lk.
 pose proof(m _ ready) as rr;rewrite ArithmeticFusedSymbolicOffsetSite.config_ren in rr.
 pose(P:=rename_parameters f Q);pose(V:=O.rename_parameters f F);pose(o:=ren f r).
 pose(inc:=ArithmeticFusedSymbolicFreshLookup.source_model _ _ _ _ _ _ _ rr).
 eapply (ArithmeticFusedSymbolicDeclarationExtension.previous J P(rn f C)(rn f a)(rn f j)Y);[exact (and_left _ _ _ (and_left _ _ _ inc))|exact lk|].
 intros K g X mv0 pre sh;rewrite ArithmeticTypingOffsetOrigin.offset_rename;cbn [rename_term].
 pose proof(m _ old) as parent;rewrite tracked_ren in parent.
 pose proof(mv0 _ parent) as par;rewrite tracked_ren in par.
 pose proof(mv0 _ rr) as ready1;rewrite ArithmeticFusedSymbolicOffsetSite.config_ren in ready1.
 pose(W:=rename_parameters g P);pose(H:=O.rename_parameters g V).
 pose(i:=ArithmeticFusedSymbolicFreshLookup.source_model _ _ _ _ _ _ _ ready1).
 pose(alloc:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ ready1))). pose(mm:=and_left _ _ _ alloc).
 eapply (ArithmeticOffsetShiftExtension.advance K (sub H)(rn g(o 0)) Zero(Succ(rn g(rn f j)))(rn g(o 3))X(rn g Y)).
 - exact (ArithmeticTypingOffsetModels.substitution_conditions _ _ mm).
 - exact (source_room _ _ _ _ _ _ _ _ ready1 (mv0 _ (m _ small))).
 - apply zero.
 - exact (scope_root _ _ _ _ _ _ _ ready1).
 - exact (at_lookup _ _ _ _ _ _ _ par pre).
 - exact (ArithmeticFusedSymbolicDeclarationExtension.raw_shift _ _ _ _ _ mm i sh).
Qed.

Definition template Q F a:=tracked(up_parameters 18 Q)(O.up_parameters 18 F)(up 18 a)(Var 3)(Var 2).
Lemma eval Q F a f D s:val 18(template Q F a)(ren f Var)(slots D s)=tracked(rename_parameters f Q)(O.rename_parameters f F)(rn f a)(s 2)(s 1).
Proof. unfold val,template;rewrite tracked_sub,ArithmeticFusedSymbolicOffsetTemplate.original,ArithmeticFusedSymbolicOffsetTemplate.offset,ArithmeticFusedSymbolicOffsetTemplate.tail;reflexivity. Qed.
Lemma eval0 Q F a D s:val 18(template Q F a)Var(slots D s)=tracked Q F a(s 2)(s 1).
Proof.
 pose proof(eval Q F a(fun i=>i)D s) as h.
 assert (eqQ:rename_parameters(fun i=>i)Q=Q) by (unfold rename_parameters;rewrite <-(map_parameters_identity Q) at 2;apply map_parameters_ext,ArithmeticClauseRenaming.term_identity).
 assert (eqF:O.rename_parameters(fun i=>i)F=F) by (unfold O.rename_parameters;rewrite <-(O.map_parameters_identity F) at 2;apply O.map_parameters_ext,ArithmeticClauseRenaming.term_identity).
 rewrite eqQ,eqF,ArithmeticClauseRenaming.term_identity in h;exact h.
Qed.
Theorem travel G Q F T A budget r p q root D0 s D (ready:derives G(cfg Q F T A budget r))
 (zero_cut:derives G(Eq(root 2)Zero))(root_ctx:derives G(Eq(root 1)(ext(r 1)(r 3))))
 (hit:derives G(path Q p q(vertex root D0)s D)):derives G(tracked Q F(r 3)(s 2)(s 1)).
Proof.
 rewrite <-(eval0 Q F(r 3)D s);eapply (ArithmeticFusedSymbolicPathInvariant.travel G Q p q root D0 s D(template Q F(r 3))Var).
 - apply bounded_tracked.
 - rewrite eval0;eapply (transport G Q F(r 3)Zero(ext(r 1)(r 3)));[apply symmetry;exact zero_cut|apply symmetry;exact root_ctx|exact (initial _ _ _ _ _ _ _ _ ready)].
 - exact hit.
 - intros J f z E a v move old ed before;rewrite eval in before|-*.
   pose proof(move _ ready) as rr;rewrite ArithmeticFusedSymbolicOffsetSite.config_ren in rr.
   pose(link:=and_right _ _ _ ed).
   pose(op:=and_left _ _ _ (and_left _ _ _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ old)))))).
   pose(b:=ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ Substitute[z 2;z 3;z 4;z 6]0 op)).
   eapply (transport J(rename_parameters f Q)(O.rename_parameters f F)(rn f(r 3))(Succ(z 2))(ext(z 1)a));[apply symmetry;field link|apply symmetry;field link|].
   exact (step _ _ _ _ _ _ _ _ _ _ rr b before).
Qed.
End ArithmeticFusedPathDeclarationSelected.
Print Assumptions ArithmeticFusedPathDeclarationSelected.travel.
