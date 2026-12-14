(** One key in the actual receiving six-rule, label and structural rewrite rows. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticCheckerProgram
 ArithmeticEquality ArithmeticFactTransport ArithmeticSubstitutionCrossModel ArithmeticTermTowerBounds.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptRoundPropagation Require Room.
From ManuscriptArithmeticTyping Require TypingProgram.
From ManuscriptPassLabels Require CertificateLabels.
From ManuscriptPassCertificateCost Require Rewrite.
From ManuscriptPassDeletedRules Require BinderInstall.
From ManuscriptDeletionAllocation Require Tables.
From ManuscriptReachSetup Require Models.
From ManuscriptReachSubstitution Require Inputs.
From ManuscriptReachPacket Require Rows.
From ManuscriptReachComputation Require Computation.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation le G x y:=(derives G(Le x y)).
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation cut:=Computation.cut.
Record result G U mid (a:env) x y C R H K S q : Type := {
 models:Models.models G(Room.raw mid)R(Room.six mid)H(Room.marks mid)K;
 trace_model:derives G(Rewrite.table(Room.six mid)S);
 subject:derives G(cut(Room.raw mid)R(a 11)(a 6)x);
 marks:derives G(cut(Room.raw mid)R(a 12)(a 7)y);
 classifier:derives G(cut(Room.raw mid)R(a 11)(a 8)C);
 paired:derives G(CertificateLabels.paired(Room.marks mid)K(Room.six mid)H
   (a 0)(a 1)(a 2)q x y C(a 9));
 trace:derives G(Rewrite.row(Room.six mid)S(it 1088 mid)(a 10)(a 5)q);
 subject_size:le G x U;
 marks_size:le G y U;
 classifier_size:le G C U;
 key_size:le G q(Room.six mid);
 raw_code:le G R(Tables.bill mid);
 six_code:le G H(Tables.bill mid);
 label_code:le G K(Tables.bill mid);
 trace_code:le G S(Tables.bill mid)
}.
Lemma open_rows G U mid a x y C R H K S q
 (xfit:le G x U)(yfit:le G y U)(cfit:le G C U)
 (rfit:le G R(Tables.bill mid))(hfit:le G H(Tables.bill mid))
 (kfit:le G K(Tables.bill mid))(sfit:le G S(Tables.bill mid))
 (rows:derives G(Rows.contents mid(Inputs.output a x y C)R H K S q)):
 result G U mid a x y C R H K S q.
Proof.
 pose(bank:=and_left _ _ _ rows);pose(fields:=and_right _ _ _ rows).
 pose(raw:=and_left _ _ _ bank);pose(rest:=and_right _ _ _ bank).
 pose(six:=and_left _ _ _ rest);pose(tables:=and_right _ _ _ rest).
 pose(labels:=and_left _ _ _ tables);pose(written:=and_right _ _ _ tables).
 pose(check:=and_left _ _ _ written);pose(cuts:=and_right _ _ _ written).
 pose(key:=and_left _ _ _ fields);pose(out:=and_right _ _ _ fields).
 constructor;[exact(Models.Build_models _ _ _ _ _ _ _ raw six labels)|exact check|
 exact(and_left _ _ _ cuts)|exact(and_left _ _ _(and_right _ _ _ cuts))|
 exact(and_right _ _ _(and_right _ _ _ cuts))|exact(and_left _ _ _ out)|exact(and_right _ _ _ out)|
 exact xfit|exact yfit|exact cfit|exact key|exact rfit|exact hfit|exact kfit|exact sfit].
Qed.
Lemma cut_eq G W R z t x y (eq:derives G(Eq x y))(old:derives G(cut W R z t x)):
 derives G(cut W R z t y).
Proof.
 eapply(ArithmeticFactTransport.transport _ _ _ _ [Zero;z;t;x]);[|exact old].
 exact(eq_reflexivity _ _,(eq_reflexivity _ _,(eq_reflexivity _ _,(eq,tt)))).
Qed.
Lemma change G U mid a x y C R H K S q x' y' C'
 (old:result G U mid a x y C R H K S q)
 (sx:derives G(Eq x x'))(hy:derives G(Eq y y'))(tc:derives G(Eq C C')):
 result G U mid a x' y' C' R H K S q.
Proof.
 destruct old as [m table sub mark cls pair row xb yb cb key raw six labels trace].
 constructor;[exact m|exact table|exact(cut_eq _ _ _ _ _ _ _ sx sub)|
 exact(cut_eq _ _ _ _ _ _ _ hy mark)|exact(cut_eq _ _ _ _ _ _ _ tc cls)|
 eapply BinderInstall.change_wires;[apply symmetry,sx|apply symmetry,hy|apply symmetry,tc|exact pair]|
 exact row|exact(left_equality _ _ _ _ sx xb)|exact(left_equality _ _ _ _ hy yb)|
 exact(left_equality _ _ _ _ tc cb)|exact key|exact raw|exact six|exact labels|exact trace].
Qed.
Lemma pin_wires G U mid a x y C R H K S q W P x' y'
 (old:result G U mid a x y C R H K S q)(raw:derives G(model W P(Succ W)))
 (s:derives G(cut W P(a 11)(a 6)x'))(h:derives G(cut W P(a 12)(a 7)y')):
 result G U mid a x' y' C R H K S q.
Proof.
 pose(cmp:=ArithmeticSubstitutionCrossModel.unique G(Room.raw mid)R W P Zero).
 destruct old as [m table sub mark cls pair row xb yb cb key rc hc kc sc] eqn:original.
 apply(change _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ old).
 - exact(cmp _ _ _ _ (Models.raw m)raw sub s).
 - exact(cmp _ _ _ _ (Models.raw m)raw mark h).
 - apply eq_reflexivity.
Qed.
Lemma pin_classifier G U mid a x y C R H K S q W P C'
 (old:result G U mid a x y C R H K S q)(raw:derives G(model W P(Succ W)))
 (c:derives G(cut W P(a 11)(a 8)C')):
 result G U mid a x y C' R H K S q.
Proof.
 eapply change;[exact old|apply eq_reflexivity|apply eq_reflexivity|].
 destruct old as [m table sub mark cls pair row xb yb cb key rc hc kc sc].
 exact(ArithmeticSubstitutionCrossModel.unique G(Room.raw mid)R W P Zero _ _ _ _ (Models.raw m)raw cls c).
Qed.
Print Assumptions pin_wires.
Print Assumptions pin_classifier.
