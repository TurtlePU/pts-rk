(** Spend the typing-phase digit on both the six rule and its label rule.
    The original cut is obtained from the physical application. *)
From Stdlib Require Import List Lia.
From ManuscriptFinalApplication Require AtSite.
From ManuscriptFinalBinder Require Write.
From ManuscriptWholePair Require Walk Schema Request.
From ManuscriptComparisonNodes Require SelectedNode.
From ManuscriptSourceWrites Require ApplicationBridge ApplicationWrite.
From ManuscriptFormedBinder Require FormationChoice Agreement.
From ManuscriptHeightEquality Require Resources.
From ManuscriptArithmeticDecoration Require SubjectTags Storage RuleStorage.
From ManuscriptSourceTyping Require PhysicalWrites.
From ManuscriptArithmeticTyping Require TypingProgram.
From ManuscriptPassLabels Require CertificateLabels.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Import BoundedWalk Payment.
From PTSrk.SelfConsistency Require Import ArithmeticModelCarrier.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation t:=Schema.trace.
Local Abbreviation app:=SubjectTags.application_case.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Arguments SelectedNode.full {G W R V H p d C s T x l k a b}.
Local Arguments SelectedNode.labels {G W R V H p d C s T x l k a b}.
Local Arguments SelectedNode.tag_rows {G W R V H p d C s T x l k a b}.
Lemma full_bound G t tags d C T A g (sel:FormationChoice.selected G t tags d C T A g):
 le G A(Storage.ceiling(t 0)).
Proof.
 destruct sel as [c rank marks h form dep bound].
 exact(Payment.within _ _ _ _ _ 1(and_left _ _ _(and_right _ _ _(and_right _ _ _ form)))).
Qed.
Section App.
Context {G e c v a b} (world:Schema.world G e)(asked:derives G(Request.inputs(t e)(e 1)c v))
 (site:Walk.site G e c v app a b).
Variables ds ac bc A B cp cq i j r base:term.
Let u:=ApplicationBridge.registers a b(v 7)(v 8)ac bc A B cp cq i j r.
Let Q:=t e 0. Let O:=t e 1.
Context (next:derives G(fact O(Succ Q)Natural[ds;Succ(a 2)]))
 (domain:FormationChoice.selected G(t e)(e 1)(a 0)(a 1)(a 4)A i)
 (family:FormationChoice.selected G(t e)(e 1)ds(binary GExtend(a 1)(a 4))(a 5)B j)
 (grades:derives G(ApplicationWrite.grades Q O u))
 (fn:derives G(ApplicationWrite.fn(v 19)(v 20)(v 17)(v 18)u(b 10)))
 (arg:derives G(ApplicationWrite.arg(v 19)(v 20)(v 17)(v 18)u(b 12)))
 (old:le G(v 21)base)(left:le G cp base)(right:le G cq base)(fee:le G(PhysicalWrites.width base)(v 22)).
Theorem at_children:derives G(Request.result v).
Proof.
 pose(reply:=AtSite.selected world asked site ds B j next family).
 pose(sub:=and_left _ _ _ reply). pose(bank:=Write.banks asked).
 pose(funds:=Write.funds asked). pose(caps:=and_right _ _ _ funds).
 pose(small:=transitive _ _ _ _ (and_left _ _ _ caps)old).
 pose(room:=transitive _ _ _ _ (RuleStorage.carrier G Q)small).
 pose(d:=and_left _ _ _(and_right _ _ _ caps)). pose(eg:=and_left _ _ _(and_right _ _ _(and_right _ _ _ caps))).
 pose(widths:=and_right _ _ _(and_right _ _ _(and_right _ _ _ caps))).
 pose(raw:=Resources.original _ _ (and_left _ _ _(and_right _ _ _(Agreement.entry _ _ _ world)))).
 pose(copy:=fun k xs=>ArithmeticModelCarrier.original_fact G Q(v 15)O(v 16)k xs(and_left _ _ _ widths)raw(and_left _ _ _ bank)).
 pose(dl:=and_left _ _ _ grades). pose(fl:=and_left _ _ _(and_right _ _ _ grades)). pose(mx:=and_right _ _ _(and_right _ _ _ grades)).
 pose(ft:=SelectedNode.tag_rows site 0 _ eq_refl). pose(atag:=SelectedNode.tag_rows site 1 _ eq_refl).
 pose(field:=fun k xs ix (row:derives G(fact O(Succ Q)k xs))=>transitive _ _ _ _ (Payment.within _ _ _ _ _ ix row)room).
 pose(tag:=fun xs ix (row:derives G(fact(e 1)(Succ(Storage.ceiling Q))Tree xs))=>transitive _ _ _ _ (Payment.within _ _ _ _ _ ix row)small).
 pose(nfit:=field _ _ 1 next).
 pose(depth:=transitive _ _ _ _ (ArithmeticOrderDeductions.successor_right _ _ _ (reflexive _ _))nfit).
 pose(reg:=ApplicationWrite.regs u(v 9)).
 assert(regs:Workspace.small G reg base).
 { intros n;do 15 (destruct n as [|n];[first[
   exact depth|exact(transitive _ _ _ _ d old)|exact(transitive _ _ _ _ eg old)|
   exact(field _ _ 0 dl)|exact(field _ _ 0 fl)|exact(field _ _ 1 dl)|exact(field _ _ 1 fl)|exact(field _ _ 2 mx)|
   exact(field _ _ 3 sub)|exact(transitive _ _ _ _ (full_bound _ _ _ _ _ _ _ _ domain)small)|
   exact(transitive _ _ _ _ (full_bound _ _ _ _ _ _ _ _ family)small)|exact(tag _ 1 ft)|exact(tag _ 1 atag)|
   exact left|exact right]|]);destruct n;apply zero. }
 pose(post:=PhysicalWrites.write G base(v 15)(v 16)(v 17)(v 18)(v 19)(v 20)app reg(b 10)(b 12)
  (and_left _ _ _(and_right _ _ _ bank))(and_right _ _ _(and_right _ _ _ bank))
  (transitive _ _ _ _ fee(Write.six_room asked))(transitive _ _ _ _ fee(Write.labels_room asked))
  regs(tag _ 2 ft)(tag _ 2 atag)
  (and_intro _ _ _ (and_left _ _ _ fn)(and_intro _ _ _(and_left _ _ _ arg)(eq_reflexivity _ _)))
  (and_intro _ _ _(copy _ _ dl)(and_intro _ _ _(copy _ _ fl)(and_intro _ _ _(copy _ _ mx)
    (and_intro _ _ _(copy _ _ sub)(eq_reflexivity _ _)))))
  (and_intro _ _ _ (and_right _ _ _ fn)(and_intro _ _ _(and_right _ _ _ arg)(eq_reflexivity _ _)))).
 eapply(Write.finish _ _ _ _ _ _ _ _ (transitive _ _ _ _ (Write.key_price _ app reg base regs)fee)
  (Write.decoded world asked site)(SelectedNode.full site)(SelectedNode.labels site)
  (eq_reflexivity _ _)(and_right _ _ _ reply)post).
Qed.
End App.
Print Assumptions at_children.
