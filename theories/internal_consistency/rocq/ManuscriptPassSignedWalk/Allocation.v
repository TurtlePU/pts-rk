(** Allocate the five auxiliary substitution tables once for an arbitrary
    deleted index. Their codes stay inside existential elimination. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticRawStaticModels ArithmeticRawStaticModelSyntax
 ArithmeticRawSubstitutionModelSyntax ArithmeticRawSubstitutionStatic ArithmeticBoundedQuantifierBlocks
 ArithmeticQuantifierBlocks ArithmeticTermTowerBounds.
From ManuscriptPassSignedWalk Require Import Frame.
From ManuscriptPassSignedWalk Require OffsetOperand.
From ManuscriptPassSignedCut Require PaidStep EndpointScopes.
From ManuscriptArithmeticTyping Require Import TypingViews TypingProgram.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptPassRounds Require RoundLogic.
From ManuscriptProbeDepth Require ScopeNodes.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term. Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation target:=ArithmeticRawSubstitutionModelSyntax.target.
Local Abbreviation env:=RoundLogic.env.
(** Slots 0..11 are Frame's public parameters. Slots 12 and 13 are the
    operand's ambient depth and erased syntax. *)
Definition layout (z:env) R T U Q D i := nth i
 [z 0;z 1;z 2;z 3;z 4;z 5;z 6;z 7;z 8;z 9;z 10;z 11;
  ArithmeticRawSubstitutionModelSyntax.offsets (z 10);R;T;ArithmeticRawSubstitutionModelSyntax.shifts (z 10);U;
  ArithmeticRawSubstitutionModelSyntax.scopes (z 10);Q;target (z 10);D;z 12;z 13] Zero.
Definition funded (z:env) := And (EndpointScopes.resources (Frame.origin z))
 (And (model (z 5) (z 6) (Succ (z 5))) (And (TypingProgram.model (z 7) (z 6) (Succ (z 5)) (z 8))
 (And (Le (it 153 (target (z 10))) (z 5)) (And (Le (Workspace.price (target (z 10))) (z 0))
 (And (Le (Workspace.price (PaidStep.cap (z 0) (z 9))) (z 7)) (And (Le (z 1) (z 9)) (Le (z 1) (z 0)))))))).
Local Abbreviation acted f z:=(RoundLogic.mapped (rn f) z).
Lemma funded_ren z f:rename_formula f (funded z)=funded (acted f z).
Proof. unfold funded,Workspace.price;cbn [rename_formula];rewrite EndpointScopes.resources_ren,model_rename,model_ren,
 !ArithmeticTermTowerBounds.iterate_rename,PaidStep.cap_ren,ArithmeticRawSubstitutionModelSyntax.target_rename.
 unfold EndpointScopes.resources,ScopeNodes.frame,Frame.origin;reflexivity. Qed.
Lemma prepare G z R T U Q D (fund:derives G (funded z))
 (data:derives G (ArithmeticRawStaticModelSyntax.point (z 10) (target (z 10)) R T U Q D))
 (operand:derives G (fact (z 11) (Succ (z 10)) Scope [z 12;z 13])) :
 derives G (Frame.services (layout z R T U Q D)).
Proof.
 pose (basis:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_left _ _ _ (and_left _ _ _ fund))))).
 pose (static:=ArithmeticRawStaticModels.ready G (z 10) (z 11) (target (z 10)) R T U Q D basis (reflexive _ _) data).
 exact (and_intro _ _ _ (ArithmeticRawSubstitutionStatic.ready _ _ _ _ static operand) fund).
Qed.
Theorem open_tables G z k Z (fund:derives G (funded z)) (cut:derives G (Le k (z 12)))
 (operand:derives G (fact (z 11) (Succ (z 10)) Scope [z 12;z 13]))
 (use:forall J f R T U Q D, moves G J f ->
   let e:=layout (acted f z) R T U Q D in derives J (Frame.services e) ->
   derives J (Frame.live e (rn f (z 12)) (rn f k) Zero (rn f (z 13))) -> derives J (rename_formula f Z)):
 derives G Z.
Proof.
 pose (tables:=ArithmeticRawStaticModels.construct G (z 10) (target (z 10))).
 unfold ArithmeticRawStaticModelSyntax.package in tables;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact tables].
 match goal with |-derives (?F::?I) _=>set (J:=F::I);set (f:=fun i=>5+i);
  assert (mv:moves G J f) by (intros P d;apply under;exact (ArithmeticBoundedQuantifierBlocks.push 5 _ _ _ d)) end.
 pose proof (mv _ fund) as funded';rewrite funded_ren in funded'.
 pose proof (mv _ operand) as src;rewrite fact_rename in src.
 pose (e:=layout (acted f z) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0)).
 assert (point:derives J (ArithmeticRawStaticModelSyntax.point (rn f (z 10)) (target (rn f (z 10)))
    (Var 4) (Var 3) (Var 2) (Var 1) (Var 0))).
 { unfold J;unfold f;rewrite <-ArithmeticRawSubstitutionModelSyntax.target_rename;apply here. }
 pose (fixed:=prepare J (acted f z) _ _ _ _ _ funded' point src).
 apply (use J f (Var 4) (Var 3) (Var 2) (Var 1) (Var 0) mv fixed).
 exact (and_intro _ _ _ (mv _ cut) (OffsetOperand.initial J (Frame.params e) (and_left _ _ _ fixed))).
Qed.
Print Assumptions open_tables.
