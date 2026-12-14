(** Terminal obligations at an original captured call after the retained
    lambda chain and all intervening products have been discharged. A
    product method sees only its reachable variable/application subcases. *)
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticTypedEnvironment ArithmeticTypedShiftLambda
 ArithmeticTypedHeadCases ArithmeticTypedSourceTransfer ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticCapturedBetaEndpoint ArithmeticParallelPassObservation
 ArithmeticFusedSymbolicSite ArithmeticFusedSymbolicSiteGraph ArithmeticFusedSymbolicSiteStep ArithmeticFusedSymbolicSiteBounds ArithmeticFusedSymbolicPlateauInduction
 ArithmeticFusedSymbolicReachedMotive ArithmeticFusedSymbolicReachedLambda ArithmeticFusedSymbolicReachedSort ArithmeticFusedSymbolicProductSubtree
 ArithmeticFusedSymbolicTargetWindow ArithmeticFusedSymbolicLambdaReturn.
Module ArithmeticFusedSymbolicCapturedFrontier.
Import StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation rn:=rename_term. Local Abbreviation ren:=ArithmeticParallelPassObservation.ren. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation st:=ArithmeticFusedSymbolicSite.state. Local Abbreviation path:=ArithmeticFusedSymbolicSiteGraph.path. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation lam:=ArithmeticTypedEnvironmentSyntax.lambda. Local Abbreviation var:=(unary TVar).
Local Abbreviation app:=(binary TApp). Local Abbreviation pi:=(binary TPi). Local Abbreviation tree:=ArithmeticFusedSymbolicProductSubtree.branches.
Local Abbreviation win:=ArithmeticFusedSymbolicTargetWindow.window. Local Abbreviation price:=ArithmeticFusedSymbolicLambdaReturn.price. Local Abbreviation inc:=ArithmeticTypedSourceTransfer.includes.
Local Abbreviation frame:=ArithmeticParallelPassObservation.frame. Local Ltac field h:=first [exact h|exact (and_left _ _ _ h)|let x:=constr:(and_right _ _ _ h) in field x].
Definition live Q Z p q root s D C:=And (st Q p q s)(And (path Q p q root s D)
 (And (win (normal_bound Q)(s 1)D)(And (nf Z (s 0)(s 11))(ty Z (s 0)D(s 11)C)))).
Lemma live_ren Q Z p q root s D C f:rename_formula f (live Q Z p q root s D C)=live (rename_parameters f Q)(rename_parameters f Z)(ren f p)(ren f q)(rn f root)(ren f s)(rn f D)(rn f C).
Proof. unfold live;cbn [rename_formula];rewrite ArithmeticFusedSymbolicSite.state_ren,ArithmeticFusedSymbolicSiteGraph.path_ren,ArithmeticFusedSymbolicTargetWindow.window_ren,
 ArithmeticHereditaryNormalSyntax.normal_rename,ArithmeticTypedEnvironmentSyntax.typing_rename;reflexivity. Qed.
Lemma path_ext Q p q p' q' root s D (a:p 0=p' 0)(b:p 5=p' 5)(c:q 0=q' 0)(d:q 5=q' 5):path Q p q root s D=path Q p' q' root s D.
Proof. unfold path,ArithmeticFusedSymbolicSiteGraph.guard,ArithmeticFusedSymbolicSiteGraph.ceiling,ArithmeticFusedSymbolicSiteGraph.closed,ArithmeticFusedSymbolicSiteGraph.rule,
 ArithmeticFusedSymbolicSiteStep.point,st,ArithmeticFusedSymbolicSite.receipt,ArithmeticFusedSymbolicSiteGraph.bound,ArithmeticFusedSymbolicSiteBounds.limit,ArithmeticFusedSymbolicSiteBounds.charges,ren;
 rewrite a,b,c,d;reflexivity. Qed.
Lemma live_comp Q Z p q root f g s D C:live (rename_parameters g(rename_parameters f Q))(rename_parameters g(rename_parameters f Z))(ren g(ren f p))(ren g(ren f q))(rn g(rn f root))s D C=
 live (rename_parameters (fun i=>g(f i))Q)(rename_parameters (fun i=>g(f i))Z)(ren (fun i=>g(f i))p)(ren (fun i=>g(f i))q)(rn (fun i=>g(f i))root)s D C.
Proof. unfold live;rewrite ArithmeticFusedSymbolicPlateauInduction.state_comp,!ArithmeticCapturedBetaEndpoint.model_comp,ArithmeticEquality.rename_term_comp.
 f_equal;f_equal;apply path_ext;apply ArithmeticEquality.rename_term_comp. Qed.
Record methods G Q Z p q root:=Methods {
 variable:forall J f s D C a,mv G J f->derives J (live (rename_parameters f Q)(rename_parameters f Z)(ren f p)(ren f q)(rn f root)s D C)->
 derives J (Eq(s 4)(var a))->derives J (ty (rename_parameters f Z)(s 0)D(s 8)(s 11));
 application:forall J f s D C a b,mv G J f->derives J (live (rename_parameters f Q)(rename_parameters f Z)(ren f p)(ren f q)(rn f root)s D C)->
 derives J (Eq(s 4)(app a b))->derives J (ty (rename_parameters f Z)(s 0)D(s 8)(s 11));
 products:forall J f s D C A B,mv G J f->derives J (live (rename_parameters f Q)(rename_parameters f Z)(ren f p)(ren f q)(rn f root)s D C)->
 derives J (Eq(s 4)(pi A B))->tree J (rename_parameters f Q)(rename_parameters f Z)(ren f p)s D A B }.
Definition dispatch G Q Z p q root J f s D C (mq:derives G (conditions Q))(mz:derives G (conditions Z))(incl:derives G (inc Q Z))
 (pay:derives G (price Q Z))(mp:derives G (frame p))(base:methods G Q Z p q root)(m:mv G J f)
 (data:derives J (live (rename_parameters f Q)(rename_parameters f Z)(ren f p)(ren f q)(rn f root)s D C))(nl:derives J (Not(lam(s 4)))):
 derives J (ty (rename_parameters f Z)(s 0)D(s 8)(s 11)).
Proof.
 pose proof (m _ mq) as mm;rewrite conditions_rename in mm.
 pose (site:=and_left _ _ _ data). pose (origin:=and_left _ _ _ (and_left _ _ _ (and_left _ _ _ (and_right _ _ _ site)))).
 eapply ArithmeticTypedHeadCases.cases;[exact mm|exact origin| |].
 - intros K g kind a move shape;pose (fg:=fun i=>g(f i));pose (lift:=ArithmeticSourceStageSelection.compose _ _ _ _ _ m move).
   pose proof (move _ data) as active;rewrite live_ren,live_comp in active;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticCapturedBetaEndpoint.model_comp.
   destruct kind;[exact (variable _ _ _ _ _ _ base K fg (ren g s)(rn g D)(rn g C)a lift active shape)|].
   eapply (ArithmeticFusedSymbolicReachedSort.typed K (rename_parameters fg Q)(rename_parameters fg Z)(ren fg p)(ren fg q)(ren g s)(rn g D)(rn g C)a);
   [rewrite <-conditions_rename;apply lift;exact mq|rewrite <-conditions_rename;apply lift;exact mz|rewrite <-ArithmeticFusedSymbolicLambdaReturn.price_ren;apply lift;exact pay|
   field active|exact shape|field active|field active].
 - intros K g kind a b move shape;pose (fg:=fun i=>g(f i));pose (lift:=ArithmeticSourceStageSelection.compose _ _ _ _ _ m move).
   pose proof (move _ data) as active;rewrite live_ren,live_comp in active;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticCapturedBetaEndpoint.model_comp.
   destruct kind.
   + eapply (ArithmeticFusedSymbolicProductSubtree.at_site K (rename_parameters fg Q)(rename_parameters fg Z)(ren fg p)(ren fg q)(ren g s)(rn g D)(rn g C)a b);
     [rewrite <-conditions_rename;apply lift;exact mq|rewrite <-conditions_rename;apply lift;exact mz|rewrite <-ArithmeticTypedSourceTransfer.includes_rename;apply lift;exact incl|
     rewrite <-ArithmeticFusedSymbolicLambdaReturn.price_ren;apply lift;exact pay|rewrite <-ArithmeticParallelPassObservation.frame_rename;apply lift;exact mp|
     field active|field active|field active|exact shape|exact (products _ _ _ _ _ _ base K fg (ren g s)(rn g D)(rn g C)a b lift active shape)].
   + apply false_elim;eapply imp_elim;[pose proof (move _ nl) as neg;cbn [Not rename_formula] in neg;rewrite ArithmeticTypedEnvironmentSyntax.lambda_rename in neg;exact neg|].
     eapply ArithmeticTypedShiftLambda.shape_equal;[apply symmetry;exact shape|apply ArithmeticTypedEnvironment.lambda_intro].
   + exact (application _ _ _ _ _ _ base K fg (ren g s)(rn g D)(rn g C)a b lift active shape).
Qed.
Definition stopped G Q Z p q root (mq:derives G (conditions Q))(mz:derives G (conditions Z))(incl:derives G (inc Q Z))
 (pay:derives G (price Q Z))(mp:derives G (frame p))(base:methods G Q Z p q root):ArithmeticFusedSymbolicReachedLambda.stopped G Q Z p q root.
Proof.
 intros J f s m site neutral;apply ArithmeticFusedSymbolicReachedMotive.intro;intros K g D C move hit w norm form.
 pose proof (move _ site) as ss;rewrite ArithmeticFusedSymbolicSite.state_ren in ss.
 assert (here0:derives K (live (rename_parameters g(rename_parameters f Q))(rename_parameters g(rename_parameters f Z))(ren g(ren f p))(ren g(ren f q))(rn g(rn f root))(ren g s)D C))
 by (apply and_intro;[exact ss|apply and_intro;[exact hit|apply and_intro;[exact w|apply and_intro;assumption]]]).
 rewrite live_comp in here0;rewrite ArithmeticCapturedBetaEndpoint.model_comp;pose proof (move _ neutral) as n;cbn [Not rename_formula] in n;rewrite ArithmeticTypedEnvironmentSyntax.lambda_rename in n.
 exact (dispatch G Q Z p q root K (fun i=>g(f i))(ren g s)D C mq mz incl pay mp base (ArithmeticSourceStageSelection.compose _ _ _ _ _ m move) here0 n).
Qed.
End ArithmeticFusedSymbolicCapturedFrontier.
Print Assumptions ArithmeticFusedSymbolicCapturedFrontier.stopped.
