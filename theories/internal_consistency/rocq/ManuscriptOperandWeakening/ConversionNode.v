(** Write the shifted conversion and its unchanged forwarding edge on labels.
    The new signed proof can differ from the old one. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticCallBounds ArithmeticPairSquaring ArithmeticTreeDeductions ArithmeticContextInsertionSyntax ArithmeticBinaryConstructors.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews GradeInduction ErasureFunctionViews.
From ManuscriptArithmeticDecoration Require SubjectTags.
From ManuscriptPassLabels Require CertificateLabels.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptOperandWeakening Require CertificatePrice Install Result.
From ManuscriptArithmeticPass Require Workspace.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation sq:=ArithmeticPairSquaring.square.
Local Ltac members:=unfold Install.fit;intros ? which;repeat destruct which as [<-|which];try contradiction;assumption.
Lemma written G V H W R L M b n D E s h g A B p e A' B' p' e' x y
 (six:derives G(TypingProgram.model V R(Succ W)H))(labels:derives G(CertificateLabels.model L M))
 (sixroom:derives G(Le(Workspace.price b)V))(labelroom:derives G(Le(Workspace.price b)L))
 (fields:Install.fit G b[n;D;E;s;h;g;A';B';p';e';x;y;node CConversion[A';B';p';e']])
 (Aprice:derives G(Le A'(sq A)))(Bprice:derives G(Le B'(sq B)))
 (childprice:derives G(Le p'(sq p)))(eqprice:derives G(Le e'(sq e)))
 (child:derives G(CertificateLabels.paired L M V H n D E p' s h A' g))
 (left:derives G(erases V H n A' x))(right:derives G(erases V H n B' y))
 (signed:derives G(fact H(Succ V)Tree[n;e';x;y])):
 derives G(Result.proof_at L M V H n D E(node CConversion[A;B;p;e])s h B' g).
Proof.
 pose (a:=fun i=>nth i[n;D;E;A';B';p';e';s;g;x;y]Zero).
 pose (l:=fun i=>nth i[A';B';p';e';h]Zero).
 apply(Result.put _ _ _ _ _ _ _ _ _ _ _ _ _ (node CConversion[A';B';p';e'])).
 - apply CertificatePrice.node_price;repeat first[assumption|apply CertificatePrice.empty|apply CertificatePrice.extend].
 - apply and_intro.
   + apply(Install.typing _ _ _ _ _ b conversion a six sixroom).
     * apply Install.at_field;intros t occ;apply fields;cbn [In] in *;tauto.
     * intros t occ;apply fields;cbn [a head_row typing snd nth In] in *;tauto.
     * cbn;auto 10.
     * apply and_intro;[exact(and_left _ _ _ child)|];apply and_intro;[exact left|];
       apply and_intro;[exact right|];apply and_intro;[exact signed|apply eq_reflexivity].
     * apply eq_reflexivity.
   + apply(Install.label _ _ _ b SubjectTags.conversion_case l labels labelroom).
     * apply Install.at_field;intros t occ;apply fields;cbn [In] in *;tauto.
     * intros t occ;apply fields;cbn [l CertificateLabels.certificate CertificateLabels.marks nth In]in *;tauto.
     * apply and_intro;[exact(and_right _ _ _ child)|apply eq_reflexivity].
Qed.
