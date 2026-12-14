(** A paid successor call retains the ordinary Apply row, both lower-rank
    substitutions and the original typing and normality of the classifier. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticHereditaryConstructors
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticFusedWorkerStep ArithmeticSourceTypedEndpoint
 ArithmeticSelectedCodomainLeaves ArithmeticOuterCodomainVariable ArithmeticFusedOuterEndpointPacket ArithmeticFusedOuterReadback ArithmeticTypedSourceTransfer
 ArithmeticTypedDestinationCarriers ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticQuantifierBlocks ArithmeticClauseFormula
 ArithmeticWitnessAssignments ArithmeticLocalAssignments ArithmeticTypedVariable ArithmeticArgumentPruning ArithmeticBinaryConstructors ArithmeticDiscreteOrder
 ArithmeticCheckerFacts ArithmeticFusedZeroFrameWitnesses.
Module ArithmeticFusedHigherReturnValue.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticClauseFormula.ArithmeticClauseFormula.
Local Abbreviation rn:=rename_term. Local Abbreviation row:=ArithmeticFusedWorkerStep.value.
Local Abbreviation sorted:=ArithmeticSelectedCodomainLeaves.sorted. Local Abbreviation typed:=ArithmeticSourceTypedEndpoint.typed.
Local Abbreviation sub:=ArithmeticFusedWorkerStep.sub. Local Abbreviation app:=ArithmeticFusedWorkerStep.app.
Local Abbreviation rep:=ArithmeticTypedEnvironmentSyntax.replaced. Local Abbreviation guard:=ArithmeticFusedWorkerStep.guards.
Local Abbreviation work P op xs:=(ArithmeticHereditaryFacts.fact (worker_table P)(Succ (worker_bound P)) op xs).
Local Abbreviation inc:=ArithmeticTypedSourceTransfer.includes.
Definition point N q n D ann t C U c v V:=And (row N q n D ann t C U v V)(sorted N n D V c).
Definition result N B q n D ann t C U c:=ArithmeticBoundedQuantifierBlocks.exists_block 2 B
 (point (up_parameters 2 N)(up 2 q)(up 2 n)(up 2 D)(up 2 ann)(up 2 t)(up 2 C)(up 2 U)(up 2 c)(Var 1)(Var 0)).
Lemma point_ren N q n D ann t C U c v V f:rename_formula f (point N q n D ann t C U c v V)=
 point (rename_parameters f N)(rn f q)(rn f n)(rn f D)(rn f ann)(rn f t)(rn f C)(rn f U)(rn f c)(rn f v)(rn f V).
Proof. unfold point;cbn [rename_formula];rewrite ArithmeticFusedWorkerStep.value_rename,ArithmeticOuterCodomainVariable.sorted_ren;reflexivity. Qed.
Lemma result_ren N B q n D ann t C U c f:rename_formula f (result N B q n D ann t C U c)=result (rename_parameters f N)
 (rn f B)(rn f q)(rn f n)(rn f D)(rn f ann)(rn f t)(rn f C)(rn f U)(rn f c).
Proof. unfold result;rewrite ArithmeticBoundedClauseSyntax.block_rename,point_ren,!up_parameters_rename,!ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Definition pack G N B q n D ann t C U c v V (bv:derives G (Le v B))(bt:derives G (Le V B))(out:derives G (point N q n D ann t C U c v V)):
 derives G (result N B q n D ann t C U c).
Proof.
 eapply (ArithmeticWitnessAssignments.witnesses _ 2 _ _ (fun i=>match i with 0=>V|_=>v end)).
 - intros [|[|i]] hi;try lia;assumption.
 - unfold point,sorted,ArithmeticSelectedCodomainLeaves.sorted;cbn [subst_formula];rewrite ArithmeticFusedWorkerStep.value_subst,
   ArithmeticTypedEnvironmentSyntax.typing_subst,ArithmeticHereditaryNormalSyntax.normal_subst,ArithmeticTypedVariable.unary_subst,
   !parameters_assign,!ArithmeticLocalAssignments.assign_up;exact out.
Defined.
Definition successor G K P N B q n D ann t C U E c v V (mk:derives G (conditions K))(mn:derives G (conditions N))
 (include:derives G (inc P N))(syntax:derives G (Le (syntax_bound K)(syntax_bound N)))(worker:derives G (Le (worker_bound K)(worker_bound N)))
 (limit:derives G (Le (worker_bound K) B))(paid:derives G (guard N B q n ann t C U))
 (push:derives G (work N ArithmeticHereditaryProgram.Push [Zero;n;U;E]))
 (body:derives G (rep K q n E t v))(form:derives G (rep K q n E C V))(typing:derives G (typed P n D v V c)):
 derives G (result N B q n D ann t C U c).
Proof.
 pose (bound:=fun b x (r:derives G (rep K q n E b x))=>transitive _ _ _ _ (ArithmeticDiscreteOrder.reflects _ _ _
 (ArithmeticCheckerFacts.field_bound _ _ _ (ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.Replace) [q;n;E;b;x] 4 r)) limit).
 pose (bv:=bound _ _ body). pose (bt:=bound _ _ form).
 pose (ret:=fun b x (r:derives G (rep K q n E b x))=>
 ArithmeticTypedDestinationCarriers.worker G K N ArithmeticHereditaryProgram.Replace [q;n;E;b;x] mk mn syntax worker r).
 pose (ts:=ArithmeticFusedWorkerStep.body_sub G N q n E t U v mn push (ret _ _ body)
 (transitive _ _ _ _ (ArithmeticFusedWorkerStep.sub_monotone _ _ _ _ _ _ _ bv) (and_left _ _ _ paid))).
 pose (cs:=ArithmeticFusedWorkerStep.body_sub G N q n E C U V mn push (ret _ _ form)
 (transitive _ _ _ _ (ArithmeticFusedWorkerStep.sub_monotone _ _ _ _ _ _ _ bt) (and_left _ _ _ (and_right _ _ _ paid)))).
 pose (ty:=ArithmeticFusedOuterReadback.typed G P N n D v v V V c include (eq_reflexivity _ _)(eq_reflexivity _ _) typing).
 eapply pack;[exact bv|exact bt|].
 apply and_intro;[apply and_intro;[exact ts|apply and_intro;[exact cs|apply and_intro]]|exact (and_right _ _ _ (and_right _ _ _ ty))].
 - eapply ArithmeticHereditaryConstructors.apply_beta;[exact (worker_model _ _ mn)|exact ts|
   eapply transitive;[eapply ArithmeticFusedWorkerStep.app_monotone;exact bv|exact (and_right _ _ _ (and_right _ _ _ paid))]].
 - apply and_intro;[exact (and_left _ _ _ ty)|exact (and_left _ _ _ (and_right _ _ _ ty))].
Defined.
End ArithmeticFusedHigherReturnValue.
Print Assumptions ArithmeticFusedHigherReturnValue.successor.
