(** Compact a processed operator or operand at the actual firing site. The
    earlier typing pays its context, classifier and grade; the pass pays its
    output subject. Only the new proof number needs a separate price. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticEquality ArithmeticTermTowerBounds ArithmeticFiniteSetActions.
From ManuscriptArithmeticPass Require DegreeProgram Workspace.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews GradeInduction.
From ManuscriptPassLabels Require CertificateLabels.
From ManuscriptOperandWeakening Require Install Conversion.
From ManuscriptPassRounds Require RoundSlot RoundBudget.
From ManuscriptRoundPropagation Require Room.
From ManuscriptFixedPass Require Resources.
From ManuscriptPositiveRouting Require HitTyping RoundBudget.
From ManuscriptCompactEntry Require Endpoint Packet.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation le G x y:=(derives G(Le x y)).
Definition key_bound v:=it 1312 v.
Definition width v:=it 1824 v.
Local Ltac take h:=first[exact h|exact(and_left _ _ _ h)|let r:=constr:(and_right _ _ _ h) in take r].
Lemma input_widths G e (fund:derives G(RoundBudget.funding e)):
 (le G(e 12)(key_bound(e 20))*le G(e 16)(key_bound(e 20)))%type.
Proof.
 assert(old:le G(e 12)(e 20))by(take fund).
 assert(w:le G(e 21)(e 20))by(take fund).
 assert(pass:derives G(Eq(e 16)(Resources.store(e 21))))by(take fund).
 split.
 - exact(transitive _ _ _ _ old(ArithmeticTermTowerBounds.increasing 1312 G(e 20))).
 - eapply left_equality;[apply ArithmeticEquality.symmetry;exact pass|].
   eapply transitive;[exact(ManuscriptPassRounds.RoundBudget.history G _ _ w)|].
   apply ArithmeticTermTowerBounds.height_monotone;unfold ManuscriptPassRounds.RoundBudget.history_levels,
    ManuscriptPassRounds.RoundBudget.service_levels,ManuscriptArithmeticPass.TowerFunding.stride.
   pose proof ManuscriptPassRounds.RoundBudget.receiver_fits;lia.
Qed.
Lemma fields G e n D E c s h d t l count A g q
 (fund:derives G(RoundBudget.funding e))(earlier:derives G(HitTyping.incoming e n D E c s h A g))
 (action:derives G(DegreeProgram.pass(e 16)(e 17)d s h t l count))(key:le G q(key_bound(e 20))):
 Install.fit G (key_bound(e 20))[n;D;E;q;t;A;g].
Proof.
 destruct(input_widths G e fund)as [old pass].
 pose(row:=and_left _ _ _ earlier).
 pose(bound:=fun i=>transitive _ _ _ _ (Workspace.field _ _ _ _ _ i row)old).
 pose(subject:=transitive _ _ _ _ (Workspace.field _ _ _ _ _ 3 action)pass).
 repeat apply Conversion.cons_fit;first[exact key|exact subject|exact(bound 0)|exact(bound 1)|exact(bound 2)|
  exact(bound 5)|exact(bound 6)|apply Conversion.nil_fit].
Qed.
Lemma on_pass G e n D E c s h d t l count A g W R V H L K q
 (fund:derives G(RoundBudget.funding e))(earlier:derives G(HitTyping.incoming e n D E c s h A g))
 (action:derives G(DegreeProgram.pass(e 16)(e 17)d s h t l count))
 (raw:derives G(model W R(Succ W)))(six:derives G(TypingProgram.model V R(Succ W)H))(marks:derives G(CertificateLabels.model L K))
 (processed:derives G(CertificateLabels.paired L K V H n D E q t l A g))(key:le G q(key_bound(e 20))):
 derives G(Packet.result(width(e 20))n D E q t l A g).
Proof.
 change(width(e 20))with(Endpoint.width(key_bound(e 20))).
 apply(Endpoint.construct G(key_bound(e 20))W R V H L K).
 - exact(and_intro _ _ _ raw(and_intro _ _ _ six(and_intro _ _ _ marks processed))).
 - exact(fields _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ fund earlier action key).
Qed.
Theorem at_hit (operator:bool) G e a h v F L U N x y cf cu c W R V H LV LH q
 (fund:derives G(RoundBudget.funding e))(site:HitTyping.site G e a h v F L U N x y cf cu c)
 (raw:derives G(model W R(Succ W)))(six:derives G(TypingProgram.model V R(Succ W)H))(marks:derives G(CertificateLabels.model LV LH))
 (processed:derives G(CertificateLabels.paired LV LH V H (a 0)(a 1)(a 2)q (if operator then F else U)
 (if operator then L else N)(if operator then HitTyping.product a else a 5)(if operator then a 13 else a 11)))
 (key:le G q(key_bound(e 20))):
 derives G(Packet.result(width(e 20))(a 0)(a 1)(a 2)q(if operator then F else U)(if operator then L else N)
 (if operator then HitTyping.product a else a 5)(if operator then a 13 else a 11)).
Proof.
 destruct site as [whole op arg orig run op_run arg_run fire];destruct operator.
 - exact(on_pass _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ fund op op_run raw six marks processed key).
 - exact(on_pass _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ fund arg arg_run raw six marks processed key).
Qed.
Lemma storage G v:le G(ArithmeticFiniteSetActions.capacity(Succ(width v)))(it 2048 v).
Proof.
 pose proof(ArithmeticTermTowerBounds.expression_bound (ArithmeticFiniteSetActions.capacity(Succ(Var 0)))G
 (fun _=>width v)(width v)(fun _=>reflexive _ _))as bill.
 eapply transitive;[exact bill|];unfold width;rewrite <-ArithmeticTermTowerBounds.iterate_add.
 apply ArithmeticTermTowerBounds.height_monotone.
 assert(tiny:ArithmeticTermTowerBounds.height(ArithmeticFiniteSetActions.capacity(Succ(Var 0)))<=16)by(vm_compute;lia);lia.
Qed.
Theorem next_digit G e i v next (valid:derives G(RoundSlot.valid e))
 (last:le G(RoundSlot.index e(e 0))(e 9))(edge:le G(Succ i)(e 0))
 (from:derives G(RoundSlot.selected e i v))(to_:derives G(RoundSlot.selected e(Succ i)next)):
 le G(ArithmeticFiniteSetActions.capacity(Succ(width v)))next.
Proof. exact(transitive _ _ _ _ (storage G v)(Room.complete _ _ _ _ _ valid last edge from to_)). Qed.
Print Assumptions at_hit.
Print Assumptions next_digit.
