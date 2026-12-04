(** Install the signed classifier change at the physical output of a hit.
    Both receiver addresses are paid from the ten displayed fields. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticCallSyntax ArithmeticTermTowerBounds
 ArithmeticTypedVariable ArithmeticDigitSubstitution.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptArithmeticTyping Require TypingProgram TypingRows.
From ManuscriptPassLabels Require CertificateLabels.
From ManuscriptPassJoins Require CertificateJoin.
From ManuscriptReachSetup Require Models.
From ManuscriptHitCommon Require Receiver.
From AgreementIntegration Require AgreementRebase.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation paired:=CertificateLabels.paired.
Definition registers n D E c s h T Y g eqp := fields[n;D;E;c;s;h;T;Y;g;eqp](fun _=>Zero).
Definition cert (a:env) := CertificateJoin.conversion_code(a 6)(a 7)(a 3)(a 9).
Definition address typing (a:env) := if typing:bool then
 CertificateJoin.type_address(a 0)(a 1)(a 2)(cert a)(a 4)(a 7)(a 8)
 else CertificateJoin.label_address(cert a)(a 5).
Lemma pay G typing a b (fit:Workspace.small G a b):le G(address typing a)(Workspace.price b).
Proof.
 pose proof(Workspace.pay G(address typing Var)a b ltac:(destruct typing;vm_compute;lia)fit)as fee.
 destruct typing;unfold address,CertificateJoin.type_address,CertificateJoin.label_address in fee|-*;
 rewrite ArithmeticCallSyntax.invoke_subst in fee;cbn [map]in fee;
 unfold cert,CertificateJoin.conversion_code,TypingProgram.node in fee;
 repeat first[rewrite ArithmeticTypedVariable.unary_subst in fee|rewrite TypingRows.codes_sub in fee|
 progress cbn [map subst_term]in fee];exact fee.
Qed.
Theorem convert G z W R V H L K Ow Or O S U P X M n D E c s h T Y g l r eqp
 (src:Models.models G W R V H L K)(orig:derives G(model Ow Or(Succ Ow)))
 (equations:derives G(TypingProgram.model O Or(Succ Ow)S))
 (dst:Receiver.worlds G U P X M)(widths:Receiver.covers G W V L z)
 (ow:le G Ow z)(op:le G O z)(room:le G(Workspace.price z)U)
 (typing:derives G(paired L K V H n D E c s h T g))
 (left:derives G(fact S(Succ O)Code[n;T;l]))(right:derives G(fact S(Succ O)Code[n;Y;r]))
 (edge:derives G(fact S(Succ O)Tree[n;eqp;l;r])):
 derives G(paired U M U X n D E(CertificateJoin.conversion_code T Y c eqp)s h Y g).
Proof.
 pose(grow:=transitive _ _ _ _ (ArithmeticTermTowerBounds.increasing 256 G z)room).
 pose(here:=Receiver.pair _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ src dst
   (Receiver.larger _ _ _ _ _ _ widths grow)typing).
 assert(copy:forall tag xs,derives G(fact S(Succ O)tag xs)->derives G(fact X(Succ U)tag xs)).
 { intros tag xs row;exact(AgreementRebase.store _ _ _ _ _ _ _ _ _ _ _ orig(Models.raw dst)
    (transitive _ _ _ _ ow grow)equations(Models.six dst)(transitive _ _ _ _ op grow)row). }
 pose(a:=registers n D E c s h T Y g eqp).
 pose(key:=and_left _ _ _ typing);pose(line:=and_right _ _ _ typing).
 assert(small:Workspace.small G a z).
 { intros [|[|[|[|[|[|[|[|[|[|i]]]]]]]]]];unfold a,registers;cbn [fields].
   all:first[exact(transitive _ _ _ _ (Workspace.field _ _ _ _ _ 0 key)(Receiver.typing_width widths))|
   exact(transitive _ _ _ _ (Workspace.field _ _ _ _ _ 1 key)(Receiver.typing_width widths))|
   exact(transitive _ _ _ _ (Workspace.field _ _ _ _ _ 2 key)(Receiver.typing_width widths))|
   exact(transitive _ _ _ _ (Workspace.field _ _ _ _ _ 3 key)(Receiver.typing_width widths))|
   exact(transitive _ _ _ _ (Workspace.field _ _ _ _ _ 4 key)(Receiver.typing_width widths))|
   exact(transitive _ _ _ _ (Workspace.field _ _ _ _ _ 1 line)(Receiver.label_width widths))|
   exact(transitive _ _ _ _ (Workspace.field _ _ _ _ _ 5 key)(Receiver.typing_width widths))|
   exact(transitive _ _ _ _ (Workspace.field _ _ _ _ _ 1 right)op)|
   exact(transitive _ _ _ _ (Workspace.field _ _ _ _ _ 6 key)(Receiver.typing_width widths))|
   exact(transitive _ _ _ _ (Workspace.field _ _ _ _ _ 1 edge)op)|apply zero]. }
 exact(CertificateJoin.conversion _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Models.six dst)(Models.labels dst)
   (reflexive _ _)here(copy _ _ left)(copy _ _ right)(copy _ _ edge)
   (transitive _ _ _ _ (pay G true a z small)room)(transitive _ _ _ _ (pay G false a z small)room)).
Qed.
Print Assumptions convert.
