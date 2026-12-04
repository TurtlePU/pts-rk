(** Post the literal four-field product certificate. The two hidden Code
    witnesses need only fit the six table in which they are read. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticOperationLeaves ArithmeticCallBounds ArithmeticArgumentPruning
 ArithmeticBinaryConstructors ArithmeticPairDeductions ArithmeticFactTransport.
From ManuscriptPassTelescope Require Import LookupBanks.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews GradeInduction ErasureFunctionViews.
From ManuscriptArithmeticDecoration Require SubjectTags.
From ManuscriptPassLabels Require CertificateLabels.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptPassCertificateCost Require Rewrite Pricing Nested Double.
From ManuscriptCertificateShells Require Constructors.
From ManuscriptOperandWeakening Require Install Conversion.
From ManuscriptOperandWalk Require Formation.
From ManuscriptPassDeletedRules Require BinderInstall.
From ManuscriptDeletionWalk Require Import Invariant Rules Services.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation zsort:=SubjectTags.zero_sort.
Local Ltac section_of a:=first[exact a|exact(and_left _ _ _ a)|let r:=constr:(and_right _ _ _ a)in section_of r].
Local Ltac collect:=repeat match goal with |-Install.fit _ _ (_::_)=>apply Conversion.cons_fit | |-Install.fit _ _ []=>exact(Conversion.nil_fit _ _)end.
Definition grades(p a:env):=And(LookupBanks.rows(bank p)10 Natural[a 3;a 7])(And(LookupBanks.rows(bank p)10 Natural[a 4;a 8])
 (And(LookupBanks.rows(bank p)10 Maximum[Succ(a 7);a 8;a 9])(LookupBanks.rows(bank p)10 Natural[a 10;a 9]))).
Definition shape(a w:env) X Y:=Eq(w 11)(prod(a 3)(a 4)X Y).
Local Definition left G tag x y b (h:derives G(Le(binary tag x y)b)):=transitive _ _ _ _
 (ArithmeticCallBounds.forget_successor _ _ _(ArithmeticBinaryConstructors.first_bound G tag x y))h.
Local Definition right G tag x y b (h:derives G(Le(binary tag x y)b)):=transitive _ _ _ _
 (ArithmeticCallBounds.forget_successor _ _ _(ArithmeticBinaryConstructors.second_bound G tag x y))h.
Local Definition un G tag x b(h:derives G(Le(unary tag x)b)):=transitive _ _ _ _
 (ArithmeticCallBounds.forget_successor _ _ _(ArithmeticPairDeductions.right_bound G(atom tag)x))h.
Theorem resident G p a w X Y l r
 (env:derives G(fixed p))(parent:derives G(inputs p(coords ax_pi a)w))(sx:derives G(shape a w X Y))
 (grade:derives G(grades p a))(fits:forall i,i<16->derives G(Le(w i)(p 25)))
 (domain:derives G(erases(p 14)(p 15)(w 1)X l))(family:derives G(erases(p 14)(p 15)(Succ(w 1))Y r)):
 derives G(answer p(coords ax_pi a)w).
Proof.
 pose(local:=and_left _ _ _ parent);pose(fund:=and_right _ _ _ parent);pose(size:=and_left _ _ _ local).
 pose(raw:=model_at(raw_banks _ p env)10 ltac:(simpl;tauto)).
 assert(lab:derives G(CertificateLabels.row(p 18)(p 19)(Formation.certificate true a)(w 10)))by(section_of local).
 pose(oldmark:=Formation.inert G true _ _ a _ (receiver _ p 2 _ eq_refl env)lab).
 assert(cutlab:derives G(cut p w(w 6)(w 10)(w 12)))by(section_of local).
 assert(zcut:derives G(cut p w(w 6)zsort(w 12))).
 { eapply(ArithmeticFactTransport.transport _ _ _ _ [w 2;w 6;w 10;w 12]);[|exact cutlab].
   exact(eq_reflexivity _ _,(eq_reflexivity _ _,(oldmark,(eq_reflexivity _ _,tt)))). }
 assert(tcut:derives G(cut p w(w 5)(sort(a 10))(w 13)))by(section_of local).
 pose(sy:=ArithmeticOperationLeaves.substitution_sort_value _ _ _ _ _ _ _ _ raw zcut).
 pose(st:=ArithmeticOperationLeaves.substitution_sort_value _ _ _ _ _ _ _ _ raw tcut).
 pose(sz:=left_equality _ _ _ _ sx(and_left _ _ _(and_right _ _ _ size))).
 pose(y_small:=right _ _ _ _ _ sz);pose(sp:=left _ _ _ _ _ sz);pose(bx:=right _ _ _ _ _ sp).
 pose(base:=left _ _ _ _ _ sp);pose(ba:=un _ _ _ _(left _ _ _ _ _ base));pose(bb:=un _ _ _ _(right _ _ _ _ _ base)).
 pose(dst:=fun i=>nth i[w 1;w 3;w 4;a 3;a 4;X;Y;a 7;a 8;a 9;a 10;l;r]Zero).
 pose(c:=Pricing.written SubjectTags.product_case dst).
 pose(tab:=receiver _ p 3 _ eq_refl env).
 pose(tr:=Constructors.typing G(p 21)(p 23)(p 24)(p 20)(w 9)(w 14)(w 15)SubjectTags.product_case a dst(fun _=>w 9)
  tab(receiver _ p 6 _ eq_refl env)ltac:(section_of fund)ltac:(section_of fund)ltac:(section_of fund)ltac:(section_of fund)
  (tt,(ba,(bb,(bx,(y_small,tt)))))).
 pose(limit:=and_right _ _ _(and_right _ _ _(and_right _ _ _ fund))).
 pose(cost:=Nested.accepted _ _ _ _ _ _ _ _ _ tab tr ltac:(section_of fund) ltac:(section_of fund) ltac:(section_of fund)).
 pose(out:=transitive _ _ _ _(transitive _ _ _ _ cost limit)(receiver _ p 8 _ eq_refl env)).
 pose(ceiling:=transitive _ _ _ _(transitive _ _ _ _(and_left _ _ _ fund)(Double.mono _ _ _(Double.operand G(w 14)(w 15))))
    (transitive _ _ _ _ limit(receiver _ p 8 _ eq_refl env))).
 pose(inc:=fun z(b:derives G(Le z(p 20)))=>transitive _ _ _ _ b ceiling).
 pose(wfit:=fun i(h:i<16)=>transitive _ _ _ _(fits i h)(receiver _ p 9 _ eq_refl env)).
 pose(na:=and_left _ _ _ grade);pose(nb:=and_left _ _ _(and_right _ _ _ grade)).
 pose(mx:=and_left _ _ _(and_right _ _ _(and_right _ _ _ grade)));pose(number:=and_right _ _ _(and_right _ _ _(and_right _ _ _ grade))).
 pose(sm:=receiver _ p 7 _ eq_refl env);pose(sixroom:=receiver _ p 4 _ eq_refl env).
 pose(towide:=transitive _ _ _ _(ArithmeticTermTowerBounds.increasing 256 G(p 22))sixroom).
 assert(fr:derives G(frame p(coords ax_pi a)w))by(section_of local).
 pose(wf:=and_right _ _ _(and_right _ _ _(and_right _ _ _ fr))).
 assert(bt:derives G(Le(w 13)(p 20)))by(section_of size). pose(bound_type:=left_equality _ _ _ _ st bt).
 assert(bh:derives G(Le(w 12)(p 20)))by(section_of size). pose(bound_mark:=left_equality _ _ _ _ sy bh).
 apply(put G p(coords ax_pi a)w c);apply and_intro;[|exact tr].
 eapply(BinderInstall.change_wires _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ sx sy st);apply and_intro.
 - apply(TypingRows.install G(p 14)(p 13)(Succ(p 12))(p 15)ax_pi dst(receiver _ p 0 _ eq_refl env)).
   + intros [|[|[|[|[|[|[|[|[|[|[|[|[|i]]]]]]]]]]]]] hi;cbn [TypingRows.arity] in hi;try lia.
     all:first[exact(Workspace.field _ _ _ _ _ 2 domain)|exact(Workspace.field _ _ _ _ _ 2 family)|
       (eapply transitive;[|exact towide];first[apply wfit;lia|apply inc;assumption|
       (eapply transitive;[|exact sm];first[exact(Workspace.field _ _ _ _ _ 1 na)|exact(Workspace.field _ _ _ _ _ 1 nb)|
       exact(Workspace.field _ _ _ _ _ 2 mx)|exact(Workspace.field _ _ _ _ _ 0 number)])])].
   + exact(and_intro _ _ _ wf(and_intro _ _ _ domain(and_intro _ _ _ family(eq_reflexivity _ _)))).
   + exact(and_intro _ _ _ na(and_intro _ _ _ nb(and_intro _ _ _ mx(and_intro _ _ _ number(eq_reflexivity _ _))))).
   + apply eq_reflexivity.
   + eapply transitive;[apply(Install.typing_address _ (p 22))|exact sixroom].
     collect;first[exact out|apply inc;assumption|apply wfit;lia|apply zero].
 - pose(v:=fun i=>nth i[a 3;a 4;X;Y]Zero).
   apply(Install.label _ _ _(p 22)SubjectTags.product_case v(receiver _ p 1 _ eq_refl env)(receiver _ p 5 _ eq_refl env)).
   + apply Install.at_field;collect;apply inc;assumption.
   + change(Install.fit G(p 22)[c;zsort]);collect;first[exact out|exact(inc _ bound_mark)].
   + apply eq_reflexivity.
Qed.
Print Assumptions resident.
