(** The physical body port, including the digit at which its pair was written. *)
From Stdlib Require Import List Lia.
From ManuscriptFinalChildStrong Require Read.
From ManuscriptFinalChild Require Stage.
From ManuscriptWholePair Require Schema Walk Request Children.
From ManuscriptFinalBinder Require Fees.
From ManuscriptComparisonNodes Require SelectedNode.
From ManuscriptArithmeticDecoration Require SubjectTags.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptSourceSix Require SignedGraft.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds ArithmeticBinaryConstructors ArithmeticCallBounds.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation t:=Schema.trace.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation rn:=rename_term.
Local Abbreviation ext:=(binary GExtend).
Local Abbreviation op:=SubjectTags.lambda_case.
Local Arguments SelectedNode.root {G W R V H p d C s T x l k a b}.
Record live G (e v a b:env) z u q:=Live {
 stage:derives G(Request.stage(t e)(b 10)z);
 room:derives G(Le(it 512 z)(v 22));
 chosen:derives G(Read.chosen e(a 3)(ext(a 1)(a 4))(a 5)(b 10)u);
 paid:derives G(Le q z);
 paired:derives G(Read.pair v(Succ(a 2))(ext(v 7)(b 11))(ext(v 8)(a 9))(b 13)(b 14)u q)
}.
Arguments stage {G e v a b z u q}.
Arguments room {G e v a b z u q}.
Arguments chosen {G e v a b z u q}.
Arguments paid {G e v a b z u q}.
Arguments paired {G e v a b z u q}.
Lemma move G J f e v a b z u q(m:mv G J f)(body:live G e v a b z u q):
 live J(act f e)(act f v)(act f a)(act f b)(rn f z)(act f u)(rn f q).
Proof.
 constructor.
 - pose proof(m _ (stage body))as H;rewrite Stage.stage_ren in H;exact H.
 - pose proof(m _ (room body))as H;cbn [rename_formula]in H;rewrite ArithmeticTermTowerBounds.iterate_rename in H;exact H.
 - pose proof(m _ (chosen body))as H;rewrite Read.chosen_ren,ArithmeticBinaryConstructors.binary_rename in H;exact H.
 - exact(m _ (paid body)).
 - pose proof(m _ (paired body))as H;unfold Read.pair in H;rewrite SignedGraft.pair_ren,!ArithmeticBinaryConstructors.binary_rename in H;exact H.
Qed.
Lemma child_cap G e c v a b i (lim:i<SubjectTags.kids op) (world:Schema.world G e)(asked:derives G(Request.inputs(t e)(e 1)c v))
 (site:Walk.site G e c v op a b):derives G(Le(SelectedNode.subtree op b i)(t e 8)).
Proof.
 pose(src:=and_left _ _ _ asked).
 pose(h:=Children.at_slot G(t e 20)(t e 8)c op b i lim(SelectedNode.root site)
  (and_left _ _ _(and_right _ _ _ src),Workspace.field _ _ _ _ _ 0(and_left _ _ _ src))).
 exact(transitive _ _ _ _(ArithmeticCallBounds.forget_successor _ _ _(and_right _ _ _ h))(Fees.horizon world asked)).
Qed.
Print Assumptions move.
