(** Write the same physical certificate in the typing and label tables.
    All local variable bounds follow from existing rows. The two address
    guards are the actual addresses at which the new rows are installed. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
  ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingRows GradeInduction.
From ManuscriptArithmeticDecoration Require SubjectTags.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptPassLabels Require CertificateLabels.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation vals xs := (fun i => nth i xs Zero).
Local Abbreviation row W R := (fact R (Succ W)).
Local Abbreviation pair := CertificateLabels.paired.
Definition conversion_code T U c p := node CConversion [T;U;c;p].
Definition app_code ca cb A B f u cf cu := node CApplication [ca;cb;A;B;f;u;cf;cu].
Definition type_address n D E c s T g := invoke ArithmeticCheckerProgram.Rule [n;D;E;c;s;T;g].
Definition label_address c h := invoke Tree [c;h].
Local Ltac field H i := exact (Workspace.field _ _ _ _ _ i H).
Local Ltac across H i inc := exact (transitive _ _ _ _ (Workspace.field _ _ _ _ _ i H) inc).

Theorem conversion G TV TH LV LH W R n D E c s h T U g x y p
  (six : derives G (TypingProgram.model TV R (Succ W) TH)) (labels : derives G (CertificateLabels.model LV LH))
  (inc : derives G (Le TV LV)) (child : derives G (pair LV LH TV TH n D E c s h T g))
  (left : derives G (row TV TH Code [n;T;x])) (right : derives G (row TV TH Code [n;U;y]))
  (equation : derives G (row TV TH Tree [n;p;x;y]))
  (type_room : derives G (Le (type_address n D E (conversion_code T U c p) s U g) TV))
  (label_room : derives G (Le (label_address (conversion_code T U c p) h) LV)) :
  derives G (pair LV LH TV TH n D E (conversion_code T U c p) s h U g).
Proof.
  pose (typing := and_left _ _ _ child). pose (marks := and_right _ _ _ child).
  apply and_intro.
  - apply (TypingRows.install G TV R (Succ W) TH TypingProgram.conversion
      (vals [n;D;E;T;U;c;p;s;g;x;y]) six).
    + intros [|[|[|[|[|[|[|[|[|[|[|i]]]]]]]]]]] hi; cbn [nth] in *;
        first [field typing 0|field typing 1|field typing 2|field typing 3|field typing 4|field typing 5|
               field typing 6|field right 1|field right 2|field left 2|field equation 1|exfalso;cbn in hi;lia].
    + apply and_intro; [exact typing|apply and_intro; [exact left|apply and_intro;
        [exact right|apply and_intro; [exact equation|apply eq_reflexivity]]]].
    + apply eq_reflexivity.
    + apply eq_reflexivity.
    + exact type_room.
  - apply (CertificateLabels.install G LV LH SubjectTags.conversion_case (vals [T;U;c;p;h]) labels).
    + intros [|[|[|[|[|i]]]]] hi; cbn [nth] in *;
        first [across left 1 inc|across right 1 inc|field marks 0|across equation 1 inc|field marks 1|exfalso;cbn in hi;lia].
    + apply and_intro; [exact marks|apply eq_reflexivity].
    + exact label_room.
Qed.

Theorem application G TV TH LV LH W R n D E ca cb A B f u cf cu hf hu i j rank U
  (six : derives G (TypingProgram.model TV R (Succ W) TH)) (labels : derives G (CertificateLabels.model LV LH))
  (raw_inc : derives G (Le W TV)) (lab_inc : derives G (Le TV LV))
  (operator : derives G (pair LV LH TV TH n D E cf f hf (prod ca cb A B) rank))
  (operand : derives G (pair LV LH TV TH n D E cu u hu A i))
  (dom_grade : derives G (row W R Natural [ca;i])) (cod_grade : derives G (row W R Natural [cb;j]))
  (max_grade : derives G (row W R Maximum [Succ i;j;rank]))
  (physical : derives G (row W R Substitute [Zero;u;B;U]))
  (type_room : derives G (Le (type_address n D E (app_code ca cb A B f u cf cu) (ap f u) U j) TV))
  (label_room : derives G (Le (label_address (app_code ca cb A B f u cf cu) (ap hf hu)) LV)) :
  derives G (pair LV LH TV TH n D E (app_code ca cb A B f u cf cu) (ap f u) (ap hf hu) U j).
Proof.
  pose (fn := and_left _ _ _ operator). pose (arg := and_left _ _ _ operand).
  pose (lf := and_right _ _ _ operator). pose (lu := and_right _ _ _ operand).
  pose (raw_lab := transitive _ _ _ _ raw_inc lab_inc).
  apply and_intro.
  - apply (TypingRows.install G TV R (Succ W) TH elim_app (vals [n;D;E;ca;cb;A;B;f;u;cf;cu;i;j;rank;U]) six).
    + intros [|[|[|[|[|[|[|[|[|[|[|[|[|[|[|k]]]]]]]]]]]]]]] hi; cbn [nth] in *;
        first [field fn 0|field fn 1|field fn 2|field fn 3|field fn 4|field fn 6|
               field arg 3|field arg 4|field arg 5|field arg 6|across dom_grade 0 raw_inc|
               across cod_grade 0 raw_inc|across cod_grade 1 raw_inc|across physical 2 raw_inc|across physical 3 raw_inc|exfalso;cbn in hi;lia].
    + apply and_intro; [exact fn|apply and_intro; [exact arg|apply eq_reflexivity]].
    + apply and_intro; [exact dom_grade|apply and_intro; [exact cod_grade|apply and_intro;
        [exact max_grade|apply and_intro; [exact physical|apply eq_reflexivity]]]].
    + apply eq_reflexivity.
    + exact type_room.
  - apply (CertificateLabels.install G LV LH SubjectTags.application_case (vals [ca;cb;A;B;f;u;cf;cu;hf;hu]) labels).
    + intros [|[|[|[|[|[|[|[|[|[|k]]]]]]]]]] hi; cbn [nth] in *;
        first [across dom_grade 0 raw_lab|across cod_grade 0 raw_lab|across arg 5 lab_inc|
               across physical 2 raw_lab|across fn 4 lab_inc|across arg 4 lab_inc|
               field lf 0|field lu 0|field lf 1|field lu 1|exfalso;cbn in hi;lia].
    + apply and_intro; [exact lf|apply and_intro; [exact lu|apply eq_reflexivity]].
    + exact label_room.
Qed.
Print Assumptions conversion.
Print Assumptions application.
