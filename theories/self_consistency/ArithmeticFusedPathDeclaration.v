(** Along an actual path of retained lambdas, an arbitrary original
    declaration below the deleted variable still has its observed
    classifier in the actual target context. The root map is empty. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup
 ArithmeticClauseRenaming ArithmeticTypingOffsetParameters ArithmeticFusedSymbolicOffsetTemplate ArithmeticFusedSymbolicOffsetSite
 ArithmeticFusedSymbolicOffsetLambdaPath ArithmeticFusedSymbolicVectorEquality ArithmeticFusedSymbolicVectorClock
 ArithmeticFusedSymbolicSite ArithmeticFusedSymbolicSiteGraph ArithmeticFusedSymbolicSiteStep ArithmeticFusedSymbolicPathInvariant
 ArithmeticFusedSymbolicPathPrices ArithmeticFusedPathDeclarationStep ArithmeticFusedSymbolicDeclarationMap
 ArithmeticTypingOffsetSetup ArithmeticFusedSymbolicOffsetRoot ArithmeticTypedSourceLeafPackets ArithmeticCapturedBinderRows
 ArithmeticFusedSymbolicFreshLookup ArithmeticFusedSymbolicTargetWindow ArithmeticTermTowerBounds ArithmeticProjectedBinderBudget
 ArithmeticTypedSourceTransfer ArithmeticParallelPassObservation.
Module ArithmeticFusedPathDeclaration.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Module O:=ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Local Abbreviation rn:=rename_term. Local Abbreviation ren:=ArithmeticParallelPassObservation.ren.
Local Abbreviation val:=ArithmeticFusedSymbolicVectorClock.value. Local Abbreviation assign:=ArithmeticFusedSymbolicVectorClock.assignment.
Local Abbreviation guarded:=ArithmeticFusedPathDeclarationStep.guarded. Local Abbreviation site:=ArithmeticFusedSymbolicOffsetSite.site.
Local Abbreviation cfg:=ArithmeticFusedSymbolicOffsetSite.config. Local Abbreviation ext:=(binary GExtend).
Local Abbreviation mapped:=ArithmeticFusedSymbolicDeclarationMap.mapped.
Local Abbreviation slots:=ArithmeticFusedSymbolicPathPrices.slots. Local Abbreviation vertex:=ArithmeticFusedSymbolicSiteGraph.vertex.
Local Abbreviation path:=ArithmeticFusedSymbolicSiteGraph.path. Local Abbreviation frame:=ArithmeticParallelPassObservation.frame.
Local Ltac field h:=first [exact h|exact (and_left _ _ _ h)|let rest:=constr:(and_right _ _ _ h) in field rest].

Definition template m Q F n j C D u:=guarded (up_parameters m Q)(O.up_parameters m F)(Var n)(Var j)(Var C)(Var D)(Var u).
Lemma eval m Q F n j C D u f v (a:n<m)(b:j<m)(c:C<m)(d:D<m)(e:u<m):
 val m(template m Q F n j C D u)(ren f Var)v=guarded (rename_parameters f Q)(O.rename_parameters f F)(v n)(v j)(v C)(v D)(v u).
Proof.
 unfold val,template;rewrite ArithmeticFusedPathDeclarationStep.guarded_sub,ArithmeticFusedSymbolicOffsetTemplate.original,ArithmeticFusedSymbolicOffsetTemplate.offset.
 assert (at0:forall i,i<m->assign m(ren f Var)v i=v i) by (intros i lt0;unfold assign;rewrite (proj2(Nat.ltb_lt _ _)lt0);reflexivity).
 cbn [subst_term];rewrite (at0 _ a),(at0 _ b),(at0 _ c),(at0 _ d),(at0 _ e);reflexivity.
Qed.
Lemma eval0 m Q F n j C D u v (a:n<m)(b:j<m)(c:C<m)(d:D<m)(e:u<m):
 val m(template m Q F n j C D u)Var v=guarded Q F(v n)(v j)(v C)(v D)(v u).
Proof.
 pose proof(eval m Q F n j C D u (fun i=>i)v a b c d e) as h.
 assert (eqQ:rename_parameters(fun i=>i)Q=Q) by (unfold rename_parameters;rewrite <-(map_parameters_identity Q) at 2;apply map_parameters_ext,ArithmeticClauseRenaming.term_identity).
 assert (eqF:O.rename_parameters(fun i=>i)F=F) by (unfold O.rename_parameters;rewrite <-(O.map_parameters_identity F) at 2;apply O.map_parameters_ext,ArithmeticClauseRenaming.term_identity).
 rewrite eqQ,eqF in h;exact h.
Qed.
Definition transport G Q F n j C D u n' j' C' D' u'
 (dn:derives G(Eq n n'))(dj:derives G(Eq j j'))(dc:derives G(Eq C C'))(dd:derives G(Eq D D'))(du:derives G(Eq u u'))
 (old:derives G(guarded Q F n j C D u)):derives G(guarded Q F n' j' C' D' u').
Proof.
 pose (a:=fun i=>nth i [n;j;C;D;u]Zero);pose(b:=fun i=>nth i[n';j';C';D';u']Zero).
 change (derives G(guarded Q F(b 0)(b 1)(b 2)(b 3)(b 4))).
 rewrite <-(eval0 5 Q F 0 1 2 3 4 b ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)).
 eapply (ArithmeticFusedSymbolicVectorEquality.transport G 5 _ Var a b);[intros [|[|[|[|[|i]]]]] hi;try lia;assumption|].
 rewrite eval0 by lia;exact old.
Qed.

Definition itinerary Q F r:=And (ArithmeticFusedSymbolicOffsetTemplate.template 18 Q F r 1 3 2 0 4)(template 18 Q F 1 3 2 0 4).
Definition evidence Q F r n j C D u:=And (site Q F r n j C D u)(guarded Q F n j C D u).
Lemma value_and m a b env v:val m (And a b)env v=And (val m a env v)(val m b env v).
Proof. reflexivity. Qed.
Lemma at_env Q F r f D s:val 18(itinerary Q F r)(ren f Var)(slots D s)=
 evidence (rename_parameters f Q)(O.rename_parameters f F)(ren f r)(s 0)(s 2)(s 1)D(s 3).
Proof. unfold itinerary,evidence;rewrite value_and.
 rewrite ArithmeticFusedSymbolicOffsetTemplate.eval,eval by lia;reflexivity. Qed.
Lemma at_root Q F r D s:val 18(itinerary Q F r)Var(slots D s)=evidence Q F r(s 0)(s 2)(s 1)D(s 3).
Proof. unfold itinerary,evidence;rewrite value_and.
 rewrite ArithmeticFusedSymbolicOffsetTemplate.eval0,eval0 by lia;reflexivity. Qed.
Definition travel G Q F T A budget r p q root D0 s D (ready:derives G(cfg Q F T A budget r))(fr:derives G(frame p))
 (base:derives G(site Q F r(root 0)(root 2)(root 1)D0(root 3)))(zero_cut:derives G(Eq (root 2) Zero))
 (hit:derives G(path Q p q(vertex root D0)s D)):derives G(guarded Q F(s 0)(s 2)(s 1)D(s 3)).
Proof.
 assert (initial:derives G(guarded Q F(root 0)(root 2)(root 1)D0(root 3))).
 { eapply (transport G Q F (root 0)Zero(root 1)D0(root 3));try apply eq_reflexivity;[apply symmetry;exact zero_cut|].
   apply imp_intro;apply ArithmeticFusedSymbolicDeclarationMap.initial. }
 assert (at_end:derives G(evidence Q F r(s 0)(s 2)(s 1)D(s 3))).
 { rewrite <-(at_root Q F r D s);eapply (ArithmeticFusedSymbolicPathInvariant.travel G Q p q root D0 s D (itinerary Q F r)Var).
   - apply bounded_and;[apply ArithmeticFusedSymbolicOffsetSite.bounded_site|apply ArithmeticFusedPathDeclarationStep.bounded_guarded].
   - rewrite at_root;apply and_intro;assumption.
   - exact hit.
   - intros J f z E a v move old ed before;rewrite at_env in before|-*.
     pose proof(move _ ready) as rr;rewrite ArithmeticFusedSymbolicOffsetSite.config_ren in rr.
     pose proof(move _ fr) as ff;rewrite ArithmeticParallelPassObservation.frame_rename in ff.
     pose (src:=and_left _ _ _ before). pose (maps:=and_right _ _ _ before).
     apply and_intro.
     + exact (ArithmeticFusedSymbolicOffsetLambdaPath.hop _ _ _ _ _ _ _ _ _ _ _ _ _ rr ff old ed src).
     + pose (after:=ArithmeticFusedPathDeclarationStep.edge_map _ _ _ _ _ _ _ _ _ _ _ _ _ rr ff old ed src maps).
       pose (link:=and_right _ _ _ ed).
       eapply (transport J (rename_parameters f Q)(O.rename_parameters f F)(Succ(z 0))(Succ(z 2))(ext(z 1)a)(ext E(v 17))(v 3));
       [apply symmetry;field link|apply symmetry;field link|apply symmetry;field link|apply eq_reflexivity|apply eq_reflexivity|exact after]. }
 exact (and_right _ _ _ at_end).
Qed.
End ArithmeticFusedPathDeclaration.
Print Assumptions ArithmeticFusedPathDeclaration.travel.
