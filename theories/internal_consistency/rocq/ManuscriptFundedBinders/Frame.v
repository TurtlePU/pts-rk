(** Pay one physical binder crossing for any of the four binder clauses.
    The child supplying its source context may itself be an equality. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticContextConstructors ArithmeticTermTowerBounds ArithmeticTypedSourceApplicationRules
 ArithmeticBinaryConstructors ArithmeticCallBounds ArithmeticContextInsertionSyntax ArithmeticCallSyntax ArithmeticModelCarrier.
From ManuscriptFormationGraph Require CutFrames CutSpine RuleGraph CutAppDescent CutAppBase CutAppTips CutBranches CutPlan.
From ManuscriptFundedApplication Require Payment.
From ManuscriptFundedBinders Require Shape Descent Guards.
From ManuscriptCutContext Require Context.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Import BoundedWalk.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation ext:=(binary GExtend).
Local Abbreviation row e op xs:=(fact(e 6)(Succ(e 5))op xs).
Definition layer G mode (e w:env) tape seed m:Type:=
 (derives G(CutFrames.traces mode e w tape seed)*
 (forall i,i<13->le G(w i)(e 0))*le G tape(e 0)*
 derives G(row e Natural[w 2;m])*derives G(row e Context[m;w 3]))%type.
Theorem append G k mode(e v w a:env) ps tape m dm A l
 (under:=CutAppDescent.below w(a 3)dm l(a 4)A)
 (next:=CutAppDescent.next_tape e w tape(a 3)dm l(a 4)A)
 (geo:derives G(CutFrames.geometry e))(setup:derives G(CutBranches.setup e))
 (old:derives G(RuleGraph.guard(e 1)(e 2)(Shape.rule k)a))
 (ns:derives G(Eq(a 0)(w 0)))(cs:derives G(Eq(a 1)(w 1)))
 (trace:derives G(CutFrames.traces mode e w tape(v 6)))
 (fields:forall i,i<13->le G(w i)(e 0))
 (bound:le G(Succ(w 5))(e 1))(tapes:le G(it 261(e 7))(e 0))
 (contexts:le G(Context.fee(e 1)(e 19))(e 7))(big:le G(it 256(e 7))(e 5))
 (rows:CutPlan.source_children G e v ps(RuleGraph.kids(Shape.rule k)a))
 (num:derives G(row e Natural[w 2;m]))(ctx:derives G(row e Context[m;w 3]))(sn:derives G(row e Natural[dm;Succ m]))
 (raise:derives G(if mode then row e Shift[Zero;w 4;l] else Eq(w 4)l))
 (dom:derives G(CutSpine.act_term mode e(w 5)(w 4)(a 4)A))(scope:derives G(row e Scope[m;A]))
 (depth:le G m(e 7))(number:le G dm(e 7))(donor:le G l(e 7)):layer G mode e under next(v 6)(Succ m).
Proof.
 pose(bounds:=Shape.inner_fields _ k _ _ _ _ _ cs rows).
 pose(wb:=and_left _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _ geo))))).
 pose(bq:=transitive _ _ _ _ (ArithmeticTermTowerBounds.increasing 256 G(e 7))big).
 pose(wq:=transitive _ _ _ _ wb bq).
 pose(b0:=transitive _ _ _ _ (ArithmeticTermTowerBounds.increasing 261 G(e 7))tapes).
 pose(w0:=transitive _ _ _ _ wb b0).
 pose(src:=and_left _ _ _(and_right _ _ _ setup));pose(dst:=and_left _ _ _(and_left _ _ _ setup)).
 pose(copy:=fun op xs=>ArithmeticModelCarrier.original_fact G(e 1)(e 5)(e 2)(e 6)op xs wq src dst).
 pose(cfit:=transitive _ _ _ _(Context.from_image G e geo setup mode w tape(v 6)(a 4)A trace(snd bounds)dom)contexts).
 destruct(Guards.original _ k _ _ _ old)as [[orig older] _].
 pose(onum:=two_equal _ _ _ _ _ _ _ _ ns(eq_reflexivity _ _)(copy _ _ orig)).
 pose(nb:=transitive _ _ _ _ (Workspace.field _ _ _ _ _ 1 orig)wb).
 pose(spine:=Descent.descend G mode e w tape(v 6)(a 2)m(a 3)dm l(a 4)A geo setup trace(fst bounds)(snd bounds)
   onum num(copy _ _ older)sn dom raise nb depth number cfit donor).
 pose(paid:=Payment.tape _ mode e under next(v 6)spine bound wb tapes).
 pose(cert:=CutAppTips.certified _ mode e under next(v 6)geo setup spine).
 assert(fit:forall i,i<13->le G(under i)(e 0)).
 { intros [|[|[|[|[|[|i]]]]]] h;try(apply fields;lia).
   exact(transitive _ _ _ _ (CutAppBase.field _ _ under 0 ltac:(lia)cert) w0).
   exact(transitive _ _ _ _ (CutAppBase.field _ _ under 1 ltac:(lia)cert) w0).
   exact(transitive _ _ _ _ (CutAppBase.field _ _ under 2 ltac:(lia)cert) b0).
   exact(transitive _ _ _ _ (CutAppBase.field _ _ under 3 ltac:(lia)cert) b0).
   exact(transitive _ _ _ _ (CutAppBase.field _ _ under 4 ltac:(lia)cert) b0).
   exact(transitive _ _ _ _ bound w0). }
 assert(cquery:le G(invoke Context[Succ m;ext(w 3)A])(e 5)).
 { set(q:=fun i=>nth i[m;ext(w 3)A]Zero).
   assert(receipt:Workspace.small G q(e 7)).
   { intros [|[|i]];unfold q;cbn[nth];first[exact depth|exact cfit|destruct i;apply zero]. }
   pose proof(Workspace.pay _ (invoke Context[Succ(Var 0);Var 1])q _ ltac:(vm_compute;lia) receipt)as d.
   rewrite ArithmeticCallSyntax.invoke_subst in d;exact(transitive _ _ _ _ d big). }
 exact(((((spine,fit),paid),sn),ArithmeticContextConstructors.extension G(e 5)(e 6)m(w 3)A dst ctx scope cquery)).
Qed.
Print Assumptions append.
