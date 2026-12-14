(** Obtain the exact target declaration required by offset weakening from
    the recorded annotation projection of either retained binder. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticHereditaryNormalSetup ArithmeticFusedSymbolicOffsetSite ArithmeticFusedSymbolicDomainPremise
 ArithmeticFusedSymbolicSortedChildren ArithmeticFusedSymbolicRecursiveBinder ArithmeticFusedSymbolicTargetWindow ArithmeticCapturedBinderRead ArithmeticCapturedBinderRows
 ArithmeticTypingOffsetParameters ArithmeticParallelPassObservation ArithmeticBinaryConstructors ArithmeticDiscreteOrder.
Module ArithmeticFusedSymbolicOffsetBinder.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation rn:=rename_term. Local Abbreviation ren:=ArithmeticParallelPassObservation.ren. Local Abbreviation cfg:=ArithmeticFusedSymbolicOffsetSite.config.
Local Abbreviation site:=ArithmeticFusedSymbolicOffsetSite.site. Local Abbreviation cell:=ArithmeticFusedSymbolicRecursiveBinder.cell. Local Abbreviation ext:=(binary GExtend).
Local Abbreviation bind:=ArithmeticCapturedBinderRead.binder. Local Abbreviation row:=ArithmeticCapturedBinderRows.row.
Local Ltac field h:=first [exact h|exact (and_left _ _ _ h)|let pp:=constr:(and_right _ _ _ h) in field pp].
Definition advance G Q F T A budget r n k C D u a b y rx script (ready:derives G(cfg Q F T A budget r))(parent:derives G(site Q F r n k C D u))
 (n1:derives G (Le (Succ n)(normal_bound Q)))(c1:derives G (Le (ext C a)(normal_bound Q)))(sh:derives G (fact(syntax_table Q)(Succ(syntax_bound Q))Shift [Zero;u;y]))
 (child:derives G(row Q n k u a rx script b)):derives G(site Q F r (Succ n)(Succ k)(ext C a)(ext D b)y).
Proof.
 eapply (ArithmeticFusedSymbolicOffsetSite.advance G Q F T A budget r n k C D u a b rx script y);[exact ready|exact parent|].
 apply and_intro;[exact n1|apply and_intro;[exact c1|apply and_intro;[|apply and_intro;assumption]]].
 eapply ArithmeticFusedSymbolicSortedChildren.extend_window;[field parent|exact (ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _
 (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.ReadN)[n;rx;script;b]3 (and_right _ _ _ child)))].
Qed.
Definition observed G Q F T A budget r mode p n k C D u t ann body raw h z new rest rounds H y
 (ready:derives G(cfg Q F T A budget r))(parent:derives G(site Q F r n k C D u))
 (n1:derives G (Le (Succ n)(normal_bound Q)))(c1:derives G (Le (ext C ann)(normal_bound Q)))(sh:derives G (fact(syntax_table Q)(Succ(syntax_bound Q))Shift [Zero;u;y]))
 (source:derives G(cell Q p n k u t raw h z rounds H))(in0:derives G(Eq t(bind mode ann body)))(out0:derives G(Eq z(bind mode new rest))):
 derives G(site Q F r (Succ n)(Succ k)(ext C ann)(ext D new)y).
Proof.
 eapply (ArithmeticFusedSymbolicDomainPremise.observed G Q p mode n k u t ann body raw h z new rest rounds H);[field ready|exact source|exact in0|exact out0|].
 intros J f rx script L move c line;rewrite ArithmeticFusedSymbolicOffsetSite.site_ren;cbn [rename_term];rewrite !ArithmeticBinaryConstructors.binary_rename.
 pose proof (move _ ready) as cfg0;rewrite ArithmeticFusedSymbolicOffsetSite.config_ren in cfg0. pose proof (move _ parent) as pp;rewrite ArithmeticFusedSymbolicOffsetSite.site_ren in pp.
 pose proof (move _ c1) as cc;cbn [rename_formula] in cc;rewrite ArithmeticBinaryConstructors.binary_rename in cc. pose proof(move _ sh) as ss;rewrite fact_rename in ss.
 eapply (advance J (rename_parameters f Q)(ArithmeticTypingOffsetParameters.rename_parameters f F)(rn f T)(rn f A)(rn f budget)(ren f r)(rn f n)(rn f k)(rn f C)(rn f D)(rn f u)
 (rn f ann)(rn f new)(rn f y)rx script);[exact cfg0|exact pp|exact (move _ n1)|exact cc|exact ss|exact (and_left _ _ _ (and_right _ _ _ c))].
Qed.
End ArithmeticFusedSymbolicOffsetBinder.
Print Assumptions ArithmeticFusedSymbolicOffsetBinder.observed.
