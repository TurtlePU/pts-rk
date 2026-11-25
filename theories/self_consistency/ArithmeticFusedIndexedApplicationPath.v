(** All four computational branches and the open codomain follow the
    original application through an arbitrary bounded paid insertion path. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticAdditionOrder ArithmeticAdditionAssociativity ArithmeticClauseFormula
 ArithmeticFormulaActions ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticTypingOffsetParameters ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticBinaryConstructors ArithmeticFusedJointPathTransport ArithmeticFusedJointPathLambda ArithmeticFusedGradedPaths
 ArithmeticFusedFutureGuardedWorld ArithmeticFusedInsertionPaths ArithmeticFusedVertexInduction ArithmeticFusedZeroFrameWitnesses
 ArithmeticFusedIndexedApplicationAdvance ArithmeticFusedIndexedApplicationPathSyntax ArithmeticFusedIndexedApplicationVertex.
Module ArithmeticFusedIndexedApplicationPath.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks.
Local Abbreviation rn:=rename_term. Local Abbreviation app:=(binary TApp).
Local Abbreviation ren:=ArithmeticFusedIndexedApplicationVertex.ren.
Local Abbreviation joint:=ArithmeticFusedIndexedApplicationVertex.joint.
Local Abbreviation world p:=(ArithmeticFusedJointPathLambda.world (joint p)).
Local Abbreviation core p:=(ArithmeticFusedFutureGuardedWorld.core (world p)).
Local Abbreviation room:=ArithmeticFusedIndexedApplicationVertex.resources.
Local Abbreviation val:=ArithmeticFusedIndexedApplicationPathSyntax.value.
Local Abbreviation motive:=ArithmeticFusedIndexedApplicationPathSyntax.motive.
Local Abbreviation ask:=ArithmeticFusedJointPathTransport.query. Local Abbreviation node:=ArithmeticFusedInsertionPaths.node.
Local Ltac field h:=first [exact h|exact (and_left _ _ _ h)|let z:=constr:(and_right _ _ _ h) in field z].
Definition name G p n D t V f u d I k Y y V' (same:derives G (Eq t (app f u))) (req:derives G (ask p n D t V d I k Y y V')):
 derives G (ask p n D (app f u) V d I k Y y V').
Proof. pose proof (eq_subst G t (app f u) (ask (ArithmeticFusedJointPathLambda.ren S p) (shift_term n) (shift_term D)
 (Var 0) (shift_term V) (shift_term d) (shift_term I) (shift_term k) (shift_term Y) (shift_term y) (shift_term V')) same) as move.
 unfold inst in move;rewrite !ArithmeticFusedJointPathTransport.query_sub,!ArithmeticFusedJointPathLambda.inst0,!ArithmeticEquality.instantiate_shift_term in move;exact (move req). Defined.
Definition arguments (l n D f u A B V s d I k Y y V':term) (i:nat):=match i with 0=>l|1=>n|2=>D|3=>f|4=>u|5=>A|6=>B|7=>V
 |8=>s|9=>d|10=>I|11=>k|12=>Y|13=>y|_=>V' end.
Definition step G p base l n D t V d I k Y y V' (fuel:derives G (room p))
 (space:derives G (Le (Add base (ArithmeticFusedFutureGuardedWorld.reach (world p))) (ArithmeticFusedJointPathLambda.width0 (joint p))))
 (old:derives G (motive p base l n D t V)) (req:derives G (ask (joint p) n D t V d I k Y y V'))
 (paid:derives G (Le (Add l d) (ArithmeticFusedFutureGuardedWorld.reach (world p)))):
 derives G (motive p base (Add l d) (Add n d) Y y V').
Proof.
 assert (balance:derives G (Eq (Add n d) (Add base (Add l d)))) by
 (eapply ArithmeticEquality.transitivity;[apply ArithmeticEquality.addition;[field old|apply eq_reflexivity]|apply ArithmeticAdditionAssociativity.associative]).
 assert (depth:derives G (Le (Add n d) (ArithmeticFusedJointPathLambda.width0 (joint p)))) by
 (eapply left_equality;[apply ArithmeticEquality.symmetry;exact balance|eapply transitive;[apply ArithmeticAdditionOrder.right_monotone;exact paid|exact space]]).
 apply and_intro;[exact balance|]. pose (cap:=ArithmeticTypingOffsetParameters.offset_bound (core p)). pose (g:=fun i=>5+i).
 eapply (eliminate 5 cap);[|exact (and_right _ _ _ old)]. unfold raise;rewrite ArithmeticFusedIndexedApplicationPathSyntax.value_ren.
 match goal with |- derives (?h::?K) _=>pose proof (here K h) as row;pose proof (ArithmeticFusedZeroFrameWitnesses.raised 5 cap G h) as carry end.
 pose proof (carry _ fuel) as fields;unfold g;rewrite ArithmeticFusedIndexedApplicationPathSyntax.resources_ren in fields.
 pose proof (carry _ req) as rq;rewrite ArithmeticFusedJointPathTransport.query_ren in rq.
 eapply (ArithmeticFusedIndexedApplicationAdvance.advance _ (ren g p) (arguments (rn g l) (rn g n) (rn g D)
 (Var 4) (Var 3) (Var 2) (Var 1) (rn g V) (Var 0) (rn g d) (rn g I) (rn g k) (rn g Y) (rn g y) (rn g V'))).
 apply and_intro;[exact fields|apply and_intro;[exact (and_right _ _ _ row)|apply and_intro;[|apply and_intro;[exact (carry _ paid)|exact (carry _ depth)]]]].
 eapply name;[field row|exact rq].
Defined.
Definition on_path G p base l n D t V l' n' Y u U (fuel:derives G (room p))
 (space:derives G (Le (Add base (ArithmeticFusedFutureGuardedWorld.reach (world p))) (ArithmeticFusedJointPathLambda.width0 (joint p))))
 (start:derives G (motive p base l n D t V))
 (path:derives G (ArithmeticFusedGradedPaths.path (world p) (ArithmeticFusedJointPathLambda.seed (joint p)) (ArithmeticFusedJointPathLambda.grade (joint p))
 (node l n D t V) (node l' n' Y u U))):derives G (motive p base l' n' Y u U).
Proof.
 rewrite <-ArithmeticFusedIndexedApplicationPathSyntax.matrix_init.
 eapply (ArithmeticFusedVertexInduction.on_path G (world p) (ArithmeticFusedJointPathLambda.seed (joint p)) (ArithmeticFusedJointPathLambda.grade (joint p))
 (ArithmeticFusedIndexedApplicationPathSyntax.matrix p base) l n D t V).
 - apply ArithmeticFusedIndexedApplicationPathSyntax.motive_bounded.
 - rewrite ArithmeticFusedIndexedApplicationPathSyntax.matrix_init;exact start.
 - exact path.
 - intros H f mv a m C x T d I k Z z R cost edge old. rewrite ArithmeticFusedIndexedApplicationPathSyntax.matrix_ren in old|-*.
   eapply (step H (ren f p) (rn f base) a m C x T d I k Z z R);[|exact (mv _ space)|exact old|exact edge|exact cost].
   pose proof (mv _ fuel) as moved;rewrite ArithmeticFusedIndexedApplicationPathSyntax.resources_ren in moved;exact moved.
Defined.
End ArithmeticFusedIndexedApplicationPath.
Print Assumptions ArithmeticFusedIndexedApplicationPath.on_path.
