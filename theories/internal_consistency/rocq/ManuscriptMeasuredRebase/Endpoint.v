(** Original measured context change for a typed term under an arbitrary
    domain equality. Both cut images cancel on their actual source shifts. *)
From Stdlib Require Import List Lia PeanoNat.
From ManuscriptMeasuredRebase Require Insertion Converted Splice Undo.
From ManuscriptChangedDomain Require Newest.
From ManuscriptMeasuredRoot Require Start Intake.
From ManuscriptFundedBoard Require Board Three.
From ManuscriptFormationGraph Require CutState CutCredit MeasuredRow.
From ManuscriptStandaloneWeak Require Site.
From ManuscriptCutOffset Require Actions.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticNumericConstructors ArithmeticScopeConstructors ArithmeticOffsetSubstitutionSetup
 ArithmeticModelCarrier ArithmeticAdditionCancellation ArithmeticTermTowerBounds ArithmeticSuccessorDeductions.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation ext:=(binary GExtend).
Local Abbreviation U:=(unary TSort).
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation row W R op xs:=(fact R(Succ W)op xs).
Definition slots (a:env) x t y u i:=nth i[a 3;ext(a 1)(a 4);Succ(a 2);a 16;a 13;Newest.fresh;y;u;x;t]Zero.
Definition fee(a:env)d h:=CutCredit.cut(Succ(a 8))(Converted.height a d)(Insertion.ceiling a h).
Definition output(a:env)x t:=tj(a 3)(ext(a 1)(a 4))x t.
Lemma packed G e j h (a:derives G(CutState.answer e j h)):
 derives G(MeasuredRow.pack(e 5)(e 6)(e 3)(e 4)j h).
Proof. eapply(CutState.take _ _ _ _ _ a);intros J f q l m data bound;rewrite MeasuredRow.ren.
 exact(MeasuredRow.put _ _ _ _ _ _ _ q l(and_left _ _ _(and_right _ _ _ data))(and_right _ _ _(and_right _ _ _ data))bound).
Qed.
Theorem from_rows G B R V0 H0 a cap1 S H K v cap2 S2 H2 K2 d c h x t y u
 (W:=Workspace.price B)(e:=Insertion.window W R a cap1 S H K)
 (D:Site.rows G W R V0 H0 a)(src:derives G(model W R(Succ W)))(dim:derives G(Depth.model V0 H0))
 (vfits:le G V0 W)(inputs:forall i,i<17->le G(a i)B)
 (tabs:derives G(Three.models(e 5)(e 3)(e 19)S H K))
 (bank:derives G(ArithmeticOffsetSubstitutionSetup.conditions(Actions.small e v)))
 (dst:derives G(Three.models(Start.raw_width(e 5)cap2)(Start.depth_width(e 5)cap2)(Board.U(e 5))S2 H2 K2))
 (domain:derives G(row W R Tree[d;ej(a 0)(a 1)(a 9)(a 4)(U(a 5))]))
 (body:derives G(row W R Tree[c;tj(a 3)(ext(a 1)(a 9))x t]))(height:derives G(Depth.tree V0 H0 c h))
 (xs:derives G(row W R Scope[Succ(a 2);x]))(ts:derives G(row W R Scope[Succ(a 2);t]))
 (sx:derives G(row W R Shift[Succ Zero;x;y]))(st:derives G(row W R Shift[Succ Zero;t;u]))
 (left:le G(Insertion.ceiling a h)cap1)(right:le G(Converted.height a d)cap1)(paid:le G(fee a d h)cap2):
 derives G(MeasuredRow.pack(Start.raw_width(e 5)cap2)S2(Start.depth_width(e 5)cap2)H2(output a x t)(fee a d h)).
Proof.
 pose(phase:=Insertion.prepare _ _ _ _ _ _ _ _ _ _ _ D src dim vfits inputs tabs bank).
 pose(operand:=packed _ _ _ _ (Converted.run _ _ _ _ _ _ _ _ _ _ _ _ D src inputs bank phase domain right)).
 pose(lift:=Insertion.at_board _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ D src dim vfits inputs tabs bank phase left body height xs ts sx st).
 destruct phase as [geo setup fees roots layout ctx store action].
 pose(raw:=and_left _ _ _ tabs);pose(md:=and_left _ _ _(and_right _ _ _ tabs)).
 pose(floor:=and_left _ _ _(and_right _ _ _ fees)).
 pose(bq:=transitive _ _ _ _ (ArithmeticTermTowerBounds.increasing 1024 G(e 7))floor).
 pose(wb:=ArithmeticTermTowerBounds.increasing 1024 G W).
 pose(wq:=transitive _ _ _ _ wb bq).
 pose(copy:=fun k a=>ArithmeticModelCarrier.original_fact G W(e 5)R S k a wq src raw).
 pose(syn:=fun i=>if Nat.ltb i 17 then a i else Zero).
 assert(small:Workspace.small G syn B).
 { intro i;unfold syn;destruct(Nat.ltb i 17)eqn:eq;[apply inputs,Nat.ltb_lt,eq|apply zero]. }
 pose(z:=ArithmeticNumericConstructors.zero _ _ _ raw(transitive _ _ _ _ (Workspace.pay G(invoke Natural[Zero;Zero])syn B ltac:(vm_compute;lia)small)wq)).
 pose(fresh:=ArithmeticScopeConstructors.leaf G true(e 5)S(Succ(a 2))(nc 0)Zero raw z
    (ArithmeticSuccessorDeductions.successor_monotone _ _ _ (zero _ _))(transitive _ _ _ _ (Workspace.pay G(invoke Scope[Succ(Var 2);Newest.fresh])syn B ltac:(vm_compute;lia)small)wq)).
 pose(b:=slots a x t y u).
 pose(site:=Splice.Site G(e 5)S(e 3)H b raw md(copy _ _ (Site.ds D))ctx fresh(copy _ _ (Site.dd D))
  (Undo.named _ _ _ _ _ _ _ _ src raw bq xs sx)(Undo.named _ _ _ _ _ _ _ _ src raw bq ts st)).
 assert(room:le G(e 3)(Start.raw_width(e 5)cap2)).
 { eapply transitive;[exact(ArithmeticTermTowerBounds.height_monotone 256 1024 ltac:(lia) G(e 5))|].
   eapply transitive;[apply(ArithmeticTermTowerBounds.increasing 1024)|apply ArithmeticAdditionCancellation.extend_right]. }
 exact(Splice.operand G(e 5)S(e 3)H b cap2 S2 H2 K2 _ _ _ _ _ site dst room paid
   (and_left _ _ _(and_right _ _ _ store))(and_right _ _ _(and_right _ _ _ store))(reflexive _ _)operand lift).
Qed.
Print Assumptions from_rows.
