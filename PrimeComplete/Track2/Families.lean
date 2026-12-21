module

public import PrimeComplete.Track2.Count
public import PrimeComplete.Track2.Order13Certificates
public import OddAssembly

@[expose] public section

namespace PrimeComplete.PalomarPell
open Track2

set_option maxHeartbeats 12000000
set_option maxRecDepth 8192

private def Each (R : ℕ → Finset ℕ → Prop) (L : List (ℕ × Finset ℕ)) : Prop :=
  ∀ d q, (d,q) ∈ L → R d q

private theorem addCase {R : ℕ → Finset ℕ → Prop} {d : ℕ} {q : Finset ℕ}
    {L : List (ℕ × Finset ℕ)} (h : R d q) (t : Each R L) : Each R ((d,q) :: L) := by
  intro a b hm
  rcases List.mem_cons.mp hm with he | ht
  · cases he
    exact h
  · exact t a b ht

private theorem noCases {R : ℕ → Finset ℕ → Prop} : Each R [] := by
  intro a b hm
  cases hm

private theorem parityAtOne {D : ℤ} (f : Pell.Solution₁ D)
    (h : ∀ {n : ℕ}, Odd n → Odd (f^n).x → False) : Even f.x := by
  by_contra he
  have ho : Odd f.x := ⟨f.x / 2, by have := Int.not_even_iff.mp he; omega⟩
  exact h (n := 1) (by exact ⟨0, rfl⟩) (by simpa using ho)

private theorem cases_exclude_all : Each (fun D Q => ∀ (f : Pell.Solution₁ (D : ℤ)) (hf : Pell.IsFundamental f)
    (n : ℕ) (hn : 0 < n)
    (hc : ∀ q ∈ Q, (q : ℤ) ∣ (f^n).y)
    (hs : ∀ q : ℕ, q.Prime → q ≠ 2 → ¬ ((q : ℤ) ∣ (D : ℤ)) →
      (q : ℤ) ∣ (f^n).y → q ∈ Q), False) allIndices := by
  unfold allIndices
  refine addCase ?_ ?_
  · exact fun f hf n hn hc hs => Order13.no_branch_5766465705 hf ⟨n, hn, hc, hs⟩
  refine addCase ?_ ?_
  · exact fun f hf n hn hc hs => Order13.no_branch_signature_8254436190 hf ⟨n, hn, hc, hs⟩
  refine addCase ?_ ?_
  · exact fun f hf n hn hc hs => Order13.no_branch_signature_10555815270 hf ⟨n, hn, hc, hs⟩
  refine addCase ?_ ?_
  · exact fun f hf n hn hc hs => Order13.no_branch_12057155565 hf ⟨n, hn, hc, hs⟩
  refine addCase ?_ ?_
  · exact fun f hf n hn hc hs => Order13.no_branch_12598876290 hf ⟨n, hn, hc, hs⟩
  refine addCase ?_ ?_
  · exact fun f hf n hn hc hs => Order13.no_branch_14714429730 hf ⟨n, hn, hc, hs⟩
  refine addCase ?_ ?_
  · exact fun f hf n hn hc hs => Order13.no_branch_15192762585 hf ⟨n, hn, hc, hs⟩
  refine addCase ?_ ?_
  · exact fun f hf n hn hc hs => Order13.no_branch_15603377790 hf ⟨n, hn, hc, hs⟩
  refine addCase ?_ ?_
  · exact fun f hf n hn hc hs => Order13.no_branch_17098474965 hf ⟨n, hn, hc, hs⟩
  refine addCase ?_ ?_
  · exact fun f hf n hn hc hs => Order13.no_branch_signature_18413742270 hf ⟨n, hn, hc, hs⟩
  refine addCase ?_ ?_
  · exact fun f hf n hn hc hs => Order13.no_branch_20404417110 hf ⟨n, hn, hc, hs⟩
  refine addCase ?_ ?_
  · exact fun f hf n hn hc hs => Order13.no_branch_20477201745 hf ⟨n, hn, hc, hs⟩
  refine addCase ?_ ?_
  · exact fun f hf n hn hc hs => Order13.no_branch_22458866430 hf ⟨n, hn, hc, hs⟩
  refine addCase ?_ ?_
  · exact fun f hf n hn hc hs => Order13.no_branch_24007753770 hf ⟨n, hn, hc, hs⟩
  refine addCase ?_ ?_
  · exact fun f hf n hn hc hs => Order13.no_branch_24114311130 hf ⟨n, hn, hc, hs⟩
  refine addCase ?_ ?_
  · exact fun f hf n hn hc hs => Order13.no_branch_25101086010 hf ⟨n, hn, hc, hs⟩
  refine addCase ?_ ?_
  · exact fun f hf n hn hc hs => Order13.no_branch_33578000610 hf ⟨n, hn, hc, hs⟩
  refine addCase ?_ ?_
  · exact fun f hf n hn hc hs => Order13.no_branch_40507291110 hf ⟨n, hn, hc, hs⟩
  refine addCase ?_ ?_
  · exact fun f hf n hn hc hs => Order13.no_branch_40954403490 hf ⟨n, hn, hc, hs⟩
  refine addCase ?_ ?_
  · exact fun f hf n hn hc hs => Order13.no_branch_41237498445 hf ⟨n, hn, hc, hs⟩
  refine addCase ?_ ?_
  · exact fun f hf n hn hc hs => Order13.no_branch_42815967285 hf ⟨n, hn, hc, hs⟩
  refine addCase ?_ ?_
  · exact fun f hf n hn hc hs => Order13.no_branch_44409613710 hf ⟨n, hn, hc, hs⟩
  refine addCase ?_ ?_
  · exact fun f hf n hn hc hs => Order13.no_branch_51177504378 hf ⟨n, hn, hc, hs⟩
  refine addCase ?_ ?_
  · exact fun f hf n hn hc hs => Order13.no_branch_52484088930 hf ⟨n, hn, hc, hs⟩
  refine addCase ?_ ?_
  · exact fun f hf n hn hc hs => Order13.no_branch_53925959505 hf ⟨n, hn, hc, hs⟩
  refine addCase ?_ ?_
  · exact fun f hf n hn hc hs => Order13.no_branch_55795023570 hf ⟨n, hn, hc, hs⟩
  refine addCase ?_ ?_
  · exact fun f hf n hn hc hs => Order13.no_branch_57082601037 hf ⟨n, hn, hc, hs⟩
  refine addCase ?_ ?_
  · exact fun f hf n hn hc hs => Order13.no_branch_signature_59856435870 hf ⟨n, hn, hc, hs⟩
  refine addCase ?_ ?_
  · exact fun f hf n hn hc hs => Order13.no_branch_60959780310 hf ⟨n, hn, hc, hs⟩
  refine addCase ?_ ?_
  · exact fun f hf n hn hc hs => Order13.no_branch_62359143990 hf ⟨n, hn, hc, hs⟩
  refine addCase ?_ ?_
  · exact fun f hf n hn hc hs => Order13.no_branch_67282234305 hf ⟨n, hn, hc, hs⟩
  refine addCase ?_ ?_
  · exact fun f hf n hn hc hs => Order13.no_branch_73793418270 hf ⟨n, hn, hc, hs⟩
  refine addCase ?_ ?_
  · exact fun f hf n hn hc hs => Order13.no_branch_78113032998 hf ⟨n, hn, hc, hs⟩
  refine addCase ?_ ?_
  · exact fun f hf n hn hc hs => Order13.no_branch_signature_81546572910 hf ⟨n, hn, hc, hs⟩
  refine addCase ?_ ?_
  · exact fun f hf n hn hc hs => Order13.no_branch_82474996890 hf ⟨n, hn, hc, hs⟩
  refine addCase ?_ ?_
  · exact fun f hf n hn hc hs => Order13.no_branch_85631934570 hf ⟨n, hn, hc, hs⟩
  refine addCase ?_ ?_
  · exact fun f hf n hn hc hs => Order13.no_branch_88419140810 hf ⟨n, hn, hc, hs⟩
  refine addCase ?_ ?_
  · exact fun f hf n hn hc hs => Order13.no_branch_103310785578 hf ⟨n, hn, hc, hs⟩
  refine addCase ?_ ?_
  · exact fun f hf n hn hc hs => Order13.no_branch_125154365910 hf ⟨n, hn, hc, hs⟩
  refine addCase ?_ ?_
  · exact fun f hf n hn hc hs => Order13.no_branch_137669802501 hf ⟨n, hn, hc, hs⟩
  refine addCase ?_ ?_
  · exact fun f hf n hn hc hs => Order13.no_branch_140207494713 hf ⟨n, hn, hc, hs⟩
  refine addCase ?_ ?_
  · exact fun f hf n hn hc hs => Order13.no_branch_142239487390 hf ⟨n, hn, hc, hs⟩
  refine addCase ?_ ?_
  · exact fun f hf n hn hc hs => Order13.no_branch_196671146430 hf ⟨n, hn, hc, hs⟩
  refine addCase ?_ ?_
  · exact fun f hf n hn hc hs => Order13.no_branch_218257003965 hf ⟨n, hn, hc, hs⟩
  refine addCase ?_ ?_
  · exact fun f hf n hn hc hs => Order13.no_branch_251654477690 hf ⟨n, hn, hc, hs⟩
  refine addCase ?_ ?_
  · exact fun f hf n hn hc hs => Order13.no_branch_275339605002 hf ⟨n, hn, hc, hs⟩
  refine addCase ?_ ?_
  · exact fun f hf n hn hc hs => Order13.no_branch_348112429665 hf ⟨n, hn, hc, hs⟩
  refine addCase ?_ ?_
  · exact fun f hf n hn hc hs => Order13.no_branch_353368482610 hf ⟨n, hn, hc, hs⟩
  refine addCase ?_ ?_
  · exact fun f hf n hn hc hs => Order13.no_branch_357520873710 hf ⟨n, hn, hc, hs⟩
  refine addCase ?_ ?_
  · exact fun f hf n hn hc hs => Order13.no_branch_390565164990 hf ⟨n, hn, hc, hs⟩
  refine addCase ?_ ?_
  · exact fun f hf n hn hc hs => Order13.no_branch_436514007930 hf ⟨n, hn, hc, hs⟩
  refine addCase ?_ ?_
  · exact fun f hf n hn hc hs => Order13.no_branch_516553927890 hf ⟨n, hn, hc, hs⟩
  refine addCase ?_ ?_
  · exact fun f hf n hn hc hs => Order13.no_branch_signature_696224859330 hf ⟨n, hn, hc, hs⟩
  refine addCase ?_ ?_
  · exact fun f hf n hn hc hs => Order13.no_branch_701037473565 hf ⟨n, hn, hc, hs⟩
  refine addCase ?_ ?_
  · exact fun f hf n hn hc hs => Order13.no_branch_852241634530 hf ⟨n, hn, hc, hs⟩
  refine addCase ?_ ?_
  · exact fun f hf n hn hc hs => Order13.no_branch_1060105447830 hf ⟨n, hn, hc, hs⟩
  refine addCase ?_ ?_
  · exact fun f hf n hn hc hs => Order13.no_branch_1789707432513 hf ⟨n, hn, hc, hs⟩
  refine addCase ?_ ?_
  · exact fun f hf n hn hc hs => Order13.no_branch_2473579378270 hf ⟨n, hn, hc, hs⟩
  refine addCase ?_ ?_
  · exact fun f hf n hn hc hs => Order13.no_branch_2897621557402 hf ⟨n, hn, hc, hs⟩
  refine addCase ?_ ?_
  · exact fun f hf n hn hc hs => Order13.no_branch_3951302123730 hf ⟨n, hn, hc, hs⟩
  refine addCase ?_ ?_
  · exact fun f hf n hn hc hs => Order13.no_branch_9814524629910 hf ⟨n, hn, hc, hs⟩
  exact noCases

theorem exclude_all (D : ℕ) (Q : Finset ℕ) (h : (D, Q) ∈ allIndices)
    (f : Pell.Solution₁ (D : ℤ)) (hf : Pell.IsFundamental f)
    (n : ℕ) (hn : 0 < n)
    (hc : ∀ q ∈ Q, (q : ℤ) ∣ (f^n).y)
    (hs : ∀ q : ℕ, q.Prime → q ≠ 2 → ¬ ((q : ℤ) ∣ (D : ℤ)) →
      (q : ℤ) ∣ (f^n).y → q ∈ Q) : False :=
  cases_exclude_all D Q h f hf n hn hc hs

private theorem cases_exclude_baseline : Each (fun D Q => ∀ (f : Pell.Solution₁ (D : ℤ)) (hf : Pell.IsFundamental f)
    (n : ℕ) (hn : Odd n) (hx : Odd (f^n).x)
    (hc : ∀ q ∈ Q, (q : ℤ) ∣ (f^n).y), False) baselineOdd := by
  unfold baselineOdd
  refine addCase ?_ ?_
  · exact fun f hf n hn hx hc => OddOrder13.no_odd_5898837945 hf hn hx hc
  refine addCase ?_ ?_
  · exact fun f hf n hn hx hc => OddOrder13.no_odd_7357214865 hf hn hx hc
  refine addCase ?_ ?_
  · exact fun f hf n hn hx hc => OddOrder13.no_odd_7713865005 hf hn hx hc
  refine addCase ?_ ?_
  · exact fun f hf n hn hx hc => OddOrder13.no_odd_8490547065 hf hn hx hc
  refine addCase ?_ ?_
  · exact fun f hf n hn hx hc => OddOrder13.no_odd_9146807670 hf hn hx hc
  refine addCase ?_ ?_
  · exact fun f hf n hn hx hc => OddOrder13.no_odd_9408444045 hf hn hx hc
  refine addCase ?_ ?_
  · exact fun f hf n hn hx hc => OddOrder13.no_odd_9841827765 hf hn hx hc
  refine addCase ?_ ?_
  · exact fun f hf n hn hx hc => OddOrder13.no_odd_10880847705 hf hn hx hc
  refine addCase ?_ ?_
  · exact fun f hf n hn hx hc => OddOrder13.no_odd_10905809145 hf hn hx hc
  refine addCase ?_ ?_
  · exact fun f hf n hn hx hc => OddOrder13.no_odd_11532931410 hf hn hx hc
  refine addCase ?_ ?_
  · exact fun f hf n hn hx hc => OddOrder13.no_odd_13467764310 hf hn hx hc
  refine addCase ?_ ?_
  · exact fun f hf n hn hx hc => OddOrder13.no_odd_13960916970 hf hn hx hc
  refine addCase ?_ ?_
  · exact fun f hf n hn hx hc => OddOrder13.no_odd_14665490385 hf hn hx hc
  refine addCase ?_ ?_
  · exact fun f hf n hn hx hc => OddOrder13.no_odd_14923738830 hf hn hx hc
  refine addCase ?_ ?_
  · exact fun f hf n hn hx hc => OddOrder13.no_odd_16789000305 hf hn hx hc
  refine addCase ?_ ?_
  · exact fun f hf n hn hx hc => OddOrder13.no_odd_18232771830 hf hn hx hc
  refine addCase ?_ ?_
  · exact fun f hf n hn hx hc => OddOrder13.no_odd_18816888090 hf hn hx hc
  refine addCase ?_ ?_
  · exact fun f hf n hn hx hc => OddOrder13.no_odd_18946958745 hf hn hx hc
  refine addCase ?_ ?_
  · exact fun f hf n hn hx hc => OddOrder13.no_odd_19907757870 hf hn hx hc
  refine addCase ?_ ?_
  · exact fun f hf n hn hx hc => OddOrder13.no_odd_20056049013 hf hn hx hc
  refine addCase ?_ ?_
  · exact fun f hf n hn hx hc => OddOrder13.no_odd_20733969165 hf hn hx hc
  refine addCase ?_ ?_
  · exact fun f hf n hn hx hc => OddOrder13.no_odd_21811618290 hf hn hx hc
  refine addCase ?_ ?_
  · exact fun f hf n hn hx hc => OddOrder13.no_odd_23262501990 hf hn hx hc
  refine addCase ?_ ?_
  · exact fun f hf n hn hx hc => OddOrder13.no_odd_23736172845 hf hn hx hc
  refine addCase ?_ ?_
  · exact fun f hf n hn hx hc => OddOrder13.no_odd_26242044465 hf hn hx hc
  refine addCase ?_ ?_
  · exact fun f hf n hn hx hc => OddOrder13.no_odd_26777879205 hf hn hx hc
  refine addCase ?_ ?_
  · exact fun f hf n hn hx hc => OddOrder13.no_odd_27897511785 hf hn hx hc
  refine addCase ?_ ?_
  · exact fun f hf n hn hx hc => OddOrder13.no_odd_28355103777 hf hn hx hc
  refine addCase ?_ ?_
  · exact fun f hf n hn hx hc => OddOrder13.no_odd_28651498590 hf hn hx hc
  refine addCase ?_ ?_
  · exact fun f hf n hn hx hc => OddOrder13.no_odd_30043474230 hf hn hx hc
  refine addCase ?_ ?_
  · exact fun f hf n hn hx hc => OddOrder13.no_odd_30913459005 hf hn hx hc
  refine addCase ?_ ?_
  · exact fun f hf n hn hx hc => OddOrder13.no_odd_33291417390 hf hn hx hc
  refine addCase ?_ ?_
  · exact fun f hf n hn hx hc => OddOrder13.no_odd_35369712105 hf hn hx hc
  refine addCase ?_ ?_
  · exact fun f hf n hn hx hc => OddOrder13.no_odd_38792587470 hf hn hx hc
  refine addCase ?_ ?_
  · exact fun f hf n hn hx hc => OddOrder13.no_odd_39441309765 hf hn hx hc
  refine addCase ?_ ?_
  · exact fun f hf n hn hx hc => OddOrder13.no_odd_39734917530 hf hn hx hc
  refine addCase ?_ ?_
  · exact fun f hf n hn hx hc => OddOrder13.no_odd_44209570405 hf hn hx hc
  refine addCase ?_ ?_
  · exact fun f hf n hn hx hc => OddOrder13.no_odd_46252700445 hf hn hx hc
  refine addCase ?_ ?_
  · exact fun f hf n hn hx hc => OddOrder13.no_odd_50198030610 hf hn hx hc
  refine addCase ?_ ?_
  · exact fun f hf n hn hx hc => OddOrder13.no_odd_51655392789 hf hn hx hc
  refine addCase ?_ ?_
  · exact fun f hf n hn hx hc => OddOrder13.no_odd_51893273670 hf hn hx hc
  refine addCase ?_ ?_
  · exact fun f hf n hn hx hc => OddOrder13.no_odd_53051484486 hf hn hx hc
  refine addCase ?_ ?_
  · exact fun f hf n hn hx hc => OddOrder13.no_odd_55990111065 hf hn hx hc
  refine addCase ?_ ?_
  · exact fun f hf n hn hx hc => OddOrder13.no_odd_56710207554 hf hn hx hc
  refine addCase ?_ ?_
  · exact fun f hf n hn hx hc => OddOrder13.no_odd_59586812285 hf hn hx hc
  refine addCase ?_ ?_
  · exact fun f hf n hn hx hc => OddOrder13.no_odd_64528157694 hf hn hx hc
  refine addCase ?_ ?_
  · exact fun f hf n hn hx hc => OddOrder13.no_odd_65094194165 hf hn hx hc
  refine addCase ?_ ?_
  · exact fun f hf n hn hx hc => OddOrder13.no_odd_65163903090 hf hn hx hc
  refine addCase ?_ ?_
  · exact fun f hf n hn hx hc => OddOrder13.no_odd_66853496710 hf hn hx hc
  refine addCase ?_ ?_
  · exact fun f hf n hn hx hc => OddOrder13.no_odd_68125898685 hf hn hx hc
  refine addCase ?_ ?_
  · exact fun f hf n hn hx hc => OddOrder13.no_odd_72682814985 hf hn hx hc
  refine addCase ?_ ?_
  · exact fun f hf n hn hx hc => OddOrder13.no_odd_85295840630 hf hn hx hc
  refine addCase ?_ ?_
  · exact fun f hf n hn hx hc => OddOrder13.no_odd_85343692434 hf hn hx hc
  refine addCase ?_ ?_
  · exact fun f hf n hn hx hc => OddOrder13.no_odd_86557685214 hf hn hx hc
  refine addCase ?_ ?_
  · exact fun f hf n hn hx hc => OddOrder13.no_odd_87302801586 hf hn hx hc
  refine addCase ?_ ?_
  · exact fun f hf n hn hx hc => OddOrder13.no_odd_89222951181 hf hn hx hc
  refine addCase ?_ ?_
  · exact fun f hf n hn hx hc => OddOrder13.no_odd_90362418630 hf hn hx hc
  refine addCase ?_ ?_
  · exact fun f hf n hn hx hc => OddOrder13.no_odd_91229464326 hf hn hx hc
  refine addCase ?_ ?_
  · exact fun f hf n hn hx hc => OddOrder13.no_odd_94517012590 hf hn hx hc
  refine addCase ?_ ?_
  · exact fun f hf n hn hx hc => OddOrder13.no_odd_96220829705 hf hn hx hc
  refine addCase ?_ ?_
  · exact fun f hf n hn hx hc => OddOrder13.no_odd_106791949290 hf hn hx hc
  refine addCase ?_ ?_
  · exact fun f hf n hn hx hc => OddOrder13.no_odd_107546929490 hf hn hx hc
  refine addCase ?_ ?_
  · exact fun f hf n hn hx hc => OddOrder13.no_odd_107851919010 hf hn hx hc
  refine addCase ?_ ?_
  · exact fun f hf n hn hx hc => OddOrder13.no_odd_112810627930 hf hn hx hc
  refine addCase ?_ ?_
  · exact fun f hf n hn hx hc => OddOrder13.no_odd_114165202074 hf hn hx hc
  refine addCase ?_ ?_
  · exact fun f hf n hn hx hc => OddOrder13.no_odd_123428098794 hf hn hx hc
  refine addCase ?_ ?_
  · exact fun f hf n hn hx hc => OddOrder13.no_odd_126507386082 hf hn hx hc
  refine addCase ?_ ?_
  · exact fun f hf n hn hx hc => OddOrder13.no_odd_134564468610 hf hn hx hc
  refine addCase ?_ ?_
  · exact fun f hf n hn hx hc => OddOrder13.no_odd_139244971866 hf hn hx hc
  refine addCase ?_ ?_
  · exact fun f hf n hn hx hc => OddOrder13.no_odd_149508729006 hf hn hx hc
  refine addCase ?_ ?_
  · exact fun f hf n hn hx hc => OddOrder13.no_odd_150992686614 hf hn hx hc
  refine addCase ?_ ?_
  · exact fun f hf n hn hx hc => OddOrder13.no_odd_152049107210 hf hn hx hc
  refine addCase ?_ ?_
  · exact fun f hf n hn hx hc => OddOrder13.no_odd_156991880045 hf hn hx hc
  refine addCase ?_ ?_
  · exact fun f hf n hn hx hc => OddOrder13.no_odd_158960430265 hf hn hx hc
  refine addCase ?_ ?_
  · exact fun f hf n hn hx hc => OddOrder13.no_odd_161405975346 hf hn hx hc
  refine addCase ?_ ?_
  · exact fun f hf n hn hx hc => OddOrder13.no_odd_172184642630 hf hn hx hc
  refine addCase ?_ ?_
  · exact fun f hf n hn hx hc => OddOrder13.no_odd_175968920490 hf hn hx hc
  refine addCase ?_ ?_
  · exact fun f hf n hn hx hc => OddOrder13.no_odd_184059445570 hf hn hx hc
  refine addCase ?_ ?_
  · exact fun f hf n hn hx hc => OddOrder13.no_odd_188390256054 hf hn hx hc
  refine addCase ?_ ?_
  · exact fun f hf n hn hx hc => OddOrder13.no_odd_200560490130 hf hn hx hc
  refine addCase ?_ ?_
  · exact fun f hf n hn hx hc => OddOrder13.no_odd_207963269670 hf hn hx hc
  refine addCase ?_ ?_
  · exact fun f hf n hn hx hc => OddOrder13.no_odd_210845643470 hf hn hx hc
  refine addCase ?_ ?_
  · exact fun f hf n hn hx hc => OddOrder13.no_odd_212021089566 hf hn hx hc
  refine addCase ?_ ?_
  · exact fun f hf n hn hx hc => OddOrder13.no_odd_232429536690 hf hn hx hc
  refine addCase ?_ ?_
  · exact fun f hf n hn hx hc => OddOrder13.no_odd_240514042314 hf hn hx hc
  refine addCase ?_ ?_
  · exact fun f hf n hn hx hc => OddOrder13.no_odd_241852355745 hf hn hx hc
  refine addCase ?_ ?_
  · exact fun f hf n hn hx hc => OddOrder13.no_odd_249181215010 hf hn hx hc
  refine addCase ?_ ?_
  · exact fun f hf n hn hx hc => OddOrder13.no_odd_269009958910 hf hn hx hc
  refine addCase ?_ ?_
  · exact fun f hf n hn hx hc => OddOrder13.no_odd_280414989426 hf hn hx hc
  refine addCase ?_ ?_
  · exact fun f hf n hn hx hc => OddOrder13.no_odd_297409837270 hf hn hx hc
  refine addCase ?_ ?_
  · exact fun f hf n hn hx hc => OddOrder13.no_odd_299753954214 hf hn hx hc
  refine addCase ?_ ?_
  · exact fun f hf n hn hx hc => OddOrder13.no_odd_316268465205 hf hn hx hc
  refine addCase ?_ ?_
  · exact fun f hf n hn hx hc => OddOrder13.no_odd_339186469930 hf hn hx hc
  refine addCase ?_ ?_
  · exact fun f hf n hn hx hc => OddOrder13.no_odd_354604036745 hf hn hx hc
  refine addCase ?_ ?_
  · exact fun f hf n hn hx hc => OddOrder13.no_odd_400856737190 hf hn hx hc
  refine addCase ?_ ?_
  · exact fun f hf n hn hx hc => OddOrder13.no_odd_410594147810 hf hn hx hc
  refine addCase ?_ ?_
  · exact fun f hf n hn hx hc => OddOrder13.no_odd_425524844094 hf hn hx hc
  refine addCase ?_ ?_
  · exact fun f hf n hn hx hc => OddOrder13.no_odd_440942410909 hf hn hx hc
  refine addCase ?_ ?_
  · exact fun f hf n hn hx hc => OddOrder13.no_odd_457519193274 hf hn hx hc
  refine addCase ?_ ?_
  · exact fun f hf n hn hx hc => OddOrder13.no_odd_458899341670 hf hn hx hc
  refine addCase ?_ ?_
  · exact fun f hf n hn hx hc => OddOrder13.no_odd_467358315710 hf hn hx hc
  refine addCase ?_ ?_
  · exact fun f hf n hn hx hc => OddOrder13.no_odd_494715875654 hf hn hx hc
  refine addCase ?_ ?_
  · exact fun f hf n hn hx hc => OddOrder13.no_odd_533772392153 hf hn hx hc
  refine addCase ?_ ?_
  · exact fun f hf n hn hx hc => OddOrder13.no_odd_542335585610 hf hn hx hc
  refine addCase ?_ ?_
  · exact fun f hf n hn hx hc => OddOrder13.no_odd_654301641994 hf hn hx hc
  refine addCase ?_ ?_
  · exact fun f hf n hn hx hc => OddOrder13.no_odd_668681897862 hf hn hx hc
  refine addCase ?_ ?_
  · exact fun f hf n hn hx hc => OddOrder13.no_odd_727871443845 hf hn hx hc
  refine addCase ?_ ?_
  · exact fun f hf n hn hx hc => OddOrder13.no_odd_747543645030 hf hn hx hc
  refine addCase ?_ ?_
  · exact fun f hf n hn hx hc => OddOrder13.no_odd_762531988790 hf hn hx hc
  refine addCase ?_ ?_
  · exact fun f hf n hn hx hc => OddOrder13.no_odd_778133666310 hf hn hx hc
  refine addCase ?_ ?_
  · exact fun f hf n hn hx hc => OddOrder13.no_odd_807029876730 hf hn hx hc
  refine addCase ?_ ?_
  · exact fun f hf n hn hx hc => OddOrder13.no_odd_822298009533 hf hn hx hc
  refine addCase ?_ ?_
  · exact fun f hf n hn hx hc => OddOrder13.no_odd_881884821818 hf hn hx hc
  refine addCase ?_ ?_
  · exact fun f hf n hn hx hc => OddOrder13.no_odd_941951280270 hf hn hx hc
  refine addCase ?_ ?_
  · exact fun f hf n hn hx hc => OddOrder13.no_odd_944876594805 hf hn hx hc
  refine addCase ?_ ?_
  · exact fun f hf n hn hx hc => OddOrder13.no_odd_1017559409790 hf hn hx hc
  refine addCase ?_ ?_
  · exact fun f hf n hn hx hc => OddOrder13.no_odd_1049138839749 hf hn hx hc
  refine addCase ?_ ?_
  · exact fun f hf n hn hx hc => OddOrder13.no_odd_1067544784306 hf hn hx hc
  refine addCase ?_ ?_
  · exact fun f hf n hn hx hc => OddOrder13.no_odd_1193138288342 hf hn hx hc
  refine addCase ?_ ?_
  · exact fun f hf n hn hx hc => OddOrder13.no_odd_1202570211570 hf hn hx hc
  refine addCase ?_ ?_
  · exact fun f hf n hn hx hc => OddOrder13.no_odd_1448810778701 hf hn hx hc
  refine addCase ?_ ?_
  · exact fun f hf n hn hx hc => OddOrder13.no_odd_1498769771070 hf hn hx hc
  refine addCase ?_ ?_
  · exact fun f hf n hn hx hc => OddOrder13.no_odd_1644596019066 hf hn hx hc
  refine addCase ?_ ?_
  · exact fun f hf n hn hx hc => OddOrder13.no_odd_1843940991074 hf hn hx hc
  refine addCase ?_ ?_
  · exact fun f hf n hn hx hc => OddOrder13.no_odd_1889753189610 hf hn hx hc
  refine addCase ?_ ?_
  · exact fun f hf n hn hx hc => OddOrder13.no_odd_1975651061865 hf hn hx hc
  refine addCase ?_ ?_
  · exact fun f hf n hn hx hc => OddOrder13.no_odd_2340386642517 hf hn hx hc
  refine addCase ?_ ?_
  · exact fun f hf n hn hx hc => OddOrder13.no_odd_2645654465454 hf hn hx hc
  refine addCase ?_ ?_
  · exact fun f hf n hn hx hc => OddOrder13.no_odd_2740993365110 hf hn hx hc
  refine addCase ?_ ?_
  · exact fun f hf n hn hx hc => OddOrder13.no_odd_3579414865026 hf hn hx hc
  refine addCase ?_ ?_
  · exact fun f hf n hn hx hc => OddOrder13.no_odd_5531822973222 hf hn hx hc
  refine addCase ?_ ?_
  · exact fun f hf n hn hx hc => OddOrder13.no_odd_7801288808390 hf hn hx hc
  refine addCase ?_ ?_
  · exact fun f hf n hn hx hc => OddOrder13.no_odd_8222980095330 hf hn hx hc
  refine addCase ?_ ?_
  · exact fun f hf n hn hx hc => OddOrder13.no_odd_8692864672206 hf hn hx hc
  refine addCase ?_ ?_
  · exact fun f hf n hn hx hc => OddOrder13.no_odd_9219704955370 hf hn hx hc
  refine addCase ?_ ?_
  · exact fun f hf n hn hx hc => OddOrder13.no_odd_14488107787010 hf hn hx hc
  refine addCase ?_ ?_
  · exact fun f hf n hn hx hc => OddOrder13.no_odd_16013171764590 hf hn hx hc
  refine addCase ?_ ?_
  · exact fun f hf n hn hx hc => OddOrder13.no_odd_27659114866110 hf hn hx hc
  refine addCase ?_ ?_
  · exact fun f hf n hn hx hc => OddOrder13.no_odd_30425026352721 hf hn hx hc
  exact noCases

theorem exclude_baseline (D : ℕ) (Q : Finset ℕ) (h : (D, Q) ∈ baselineOdd)
    (f : Pell.Solution₁ (D : ℤ)) (hf : Pell.IsFundamental f)
    (n : ℕ) (hn : Odd n) (hx : Odd (f^n).x)
    (hc : ∀ q ∈ Q, (q : ℤ) ∣ (f^n).y) : False :=
  cases_exclude_baseline D Q h f hf n hn hx hc

private theorem cases_even_base : Each (fun D Q => ∀ (f : Pell.Solution₁ (D : ℤ)) (hf : Pell.IsFundamental f), Even f.x) evenBase := by
  unfold evenBase
  refine addCase ?_ ?_
  · exact fun f hf => parityAtOne f (fun hn hx => OddOrder13.no_odd_5277907635 hf hn hx)
  refine addCase ?_ ?_
  · exact fun f hf => parityAtOne f (fun hn hx => OddOrder13.no_odd_7801688895 hf hn hx)
  refine addCase ?_ ?_
  · exact fun f hf => parityAtOne f (fun hn hx => OddOrder13.no_odd_9116385915 hf hn hx)
  refine addCase ?_ ?_
  · exact fun f hf => parityAtOne f (fun hn hx => OddOrder13.no_odd_10515319815 hf hn hx)
  refine addCase ?_ ?_
  · exact fun f hf => parityAtOne f (fun hn hx => OddOrder13.no_odd_11229433215 hf hn hx)
  refine addCase ?_ ?_
  · exact fun f hf => parityAtOne f (fun hn hx => OddOrder13.no_odd_11487210735 hf hn hx)
  refine addCase ?_ ?_
  · exact fun f hf => parityAtOne f (fun hn hx => OddOrder13.no_odd_11631250995 hf hn hx)
  refine addCase ?_ ?_
  · exact fun f hf => parityAtOne f (fun hn hx => OddOrder13.no_odd_12409261095 hf hn hx)
  refine addCase ?_ ?_
  · exact fun f hf => parityAtOne f (fun hn hx => OddOrder13.no_odd_13016610915 hf hn hx)
  refine addCase ?_ ?_
  · exact fun f hf => parityAtOne f (fun hn hx => OddOrder13.no_odd_13416097695 hf hn hx)
  refine addCase ?_ ?_
  · exact fun f hf => parityAtOne f (fun hn hx => OddOrder13.no_odd_13750802835 hf hn hx)
  refine addCase ?_ ?_
  · exact fun f hf => parityAtOne f (fun hn hx => OddOrder13.no_odd_15021737115 hf hn hx)
  refine addCase ?_ ?_
  · exact fun f hf => parityAtOne f (fun hn hx => OddOrder13.no_odd_16645708695 hf hn hx)
  refine addCase ?_ ?_
  · exact fun f hf => parityAtOne f (fun hn hx => OddOrder13.no_odd_18277680135 hf hn hx)
  refine addCase ?_ ?_
  · exact fun f hf => parityAtOne f (fun hn hx => OddOrder13.no_odd_19841545815 hf hn hx)
  refine addCase ?_ ?_
  · exact fun f hf => parityAtOne f (fun hn hx => OddOrder13.no_odd_21237628335 hf hn hx)
  refine addCase ?_ ?_
  · exact fun f hf => parityAtOne f (fun hn hx => OddOrder13.no_odd_21986577795 hf hn hx)
  refine addCase ?_ ?_
  · exact fun f hf => parityAtOne f (fun hn hx => OddOrder13.no_odd_22204806855 hf hn hx)
  refine addCase ?_ ?_
  · exact fun f hf => parityAtOne f (fun hn hx => OddOrder13.no_odd_23937864951 hf hn hx)
  refine addCase ?_ ?_
  · exact fun f hf => parityAtOne f (fun hn hx => OddOrder13.no_odd_25946636835 hf hn hx)
  refine addCase ?_ ?_
  · exact fun f hf => parityAtOne f (fun hn hx => OddOrder13.no_odd_30479890155 hf hn hx)
  refine addCase ?_ ?_
  · exact fun f hf => parityAtOne f (fun hn hx => OddOrder13.no_odd_31179571995 hf hn hx)
  refine addCase ?_ ?_
  · exact fun f hf => parityAtOne f (fun hn hx => OddOrder13.no_odd_32264078847 hf hn hx)
  refine addCase ?_ ?_
  · exact fun f hf => parityAtOne f (fun hn hx => OddOrder13.no_odd_33843188379 hf hn hx)
  refine addCase ?_ ?_
  · exact fun f hf => parityAtOne f (fun hn hx => OddOrder13.no_odd_36228895395 hf hn hx)
  refine addCase ?_ ?_
  · exact fun f hf => parityAtOne f (fun hn hx => OddOrder13.no_odd_36896709135 hf hn hx)
  refine addCase ?_ ?_
  · exact fun f hf => parityAtOne f (fun hn hx => OddOrder13.no_odd_42647920315 hf hn hx)
  refine addCase ?_ ?_
  · exact fun f hf => parityAtOne f (fun hn hx => OddOrder13.no_odd_49730347095 hf hn hx)
  refine addCase ?_ ?_
  · exact fun f hf => parityAtOne f (fun hn hx => OddOrder13.no_odd_67461255771 hf hn hx)
  refine addCase ?_ ?_
  · exact fun f hf => parityAtOne f (fun hn hx => OddOrder13.no_odd_71119743695 hf hn hx)
  refine addCase ?_ ?_
  · exact fun f hf => parityAtOne f (fun hn hx => OddOrder13.no_odd_75496343307 hf hn hx)
  refine addCase ?_ ?_
  · exact fun f hf => parityAtOne f (fun hn hx => OddOrder13.no_odd_102856748995 hf hn hx)
  refine addCase ?_ ?_
  · exact fun f hf => parityAtOne f (fun hn hx => OddOrder13.no_odd_103981634835 hf hn hx)
  refine addCase ?_ ?_
  · exact fun f hf => parityAtOne f (fun hn hx => OddOrder13.no_odd_117471144219 hf hn hx)
  refine addCase ?_ ?_
  · exact fun f hf => parityAtOne f (fun hn hx => OddOrder13.no_odd_123178244343 hf hn hx)
  refine addCase ?_ ?_
  · exact fun f hf => parityAtOne f (fun hn hx => OddOrder13.no_odd_161320394235 hf hn hx)
  refine addCase ?_ ?_
  · exact fun f hf => parityAtOne f (fun hn hx => OddOrder13.no_odd_162700675683 hf hn hx)
  refine addCase ?_ ?_
  · exact fun f hf => parityAtOne f (fun hn hx => OddOrder13.no_odd_178760436855 hf hn hx)
  refine addCase ?_ ?_
  · exact fun f hf => parityAtOne f (fun hn hx => OddOrder13.no_odd_216394213035 hf hn hx)
  refine addCase ?_ ?_
  · exact fun f hf => parityAtOne f (fun hn hx => OddOrder13.no_odd_228073660815 hf hn hx)
  refine addCase ?_ ?_
  · exact fun f hf => parityAtOne f (fun hn hx => OddOrder13.no_odd_242623814615 hf hn hx)
  refine addCase ?_ ?_
  · exact fun f hf => parityAtOne f (fun hn hx => OddOrder13.no_odd_247357937827 hf hn hx)
  refine addCase ?_ ?_
  · exact fun f hf => parityAtOne f (fun hn hx => OddOrder13.no_odd_274099336511 hf hn hx)
  refine addCase ?_ ?_
  · exact fun f hf => parityAtOne f (fun hn hx => OddOrder13.no_odd_373771822515 hf hn hx)
  refine addCase ?_ ?_
  · exact fun f hf => parityAtOne f (fun hn hx => OddOrder13.no_odd_377481716535 hf hn hx)
  refine addCase ?_ ?_
  · exact fun f hf => parityAtOne f (fun hn hx => OddOrder13.no_odd_381265994395 hf hn hx)
  refine addCase ?_ ?_
  · exact fun f hf => parityAtOne f (fun hn hx => OddOrder13.no_odd_389066833155 hf hn hx)
  refine addCase ?_ ?_
  · exact fun f hf => parityAtOne f (fun hn hx => OddOrder13.no_odd_508779704895 hf hn hx)
  refine addCase ?_ ?_
  · exact fun f hf => parityAtOne f (fun hn hx => OddOrder13.no_odd_587355721095 hf hn hx)
  refine addCase ?_ ?_
  · exact fun f hf => parityAtOne f (fun hn hx => OddOrder13.no_odd_749384885535 hf hn hx)
  refine addCase ?_ ?_
  · exact fun f hf => parityAtOne f (fun hn hx => OddOrder13.no_odd_1236789689135 hf hn hx)
  refine addCase ?_ ?_
  · exact fun f hf => parityAtOne f (fun hn hx => OddOrder13.no_odd_1322827232727 hf hn hx)
  refine addCase ?_ ?_
  · exact fun f hf => parityAtOne f (fun hn hx => OddOrder13.no_odd_2765911486611 hf hn hx)
  refine addCase ?_ ?_
  · exact fun f hf => parityAtOne f (fun hn hx => OddOrder13.no_odd_8006585882295 hf hn hx)
  exact noCases

theorem even_base (D : ℕ) (Q : Finset ℕ) (h : (D, Q) ∈ evenBase)
    (f : Pell.Solution₁ (D : ℤ)) (hf : Pell.IsFundamental f) :
    Even f.x :=
  cases_even_base D Q h f hf

private theorem cases_exclude_additional : Each (fun D Q => ∀ (f : Pell.Solution₁ (D : ℤ)) (hf : Pell.IsFundamental f)
    (n : ℕ) (hn : Odd n) (hx : Odd (f^n).x)
    (hc : ∀ q ∈ Q, (q : ℤ) ∣ (f^n).y), False) additionalOdd := by
  unfold additionalOdd
  refine addCase ?_ ?_
  · exact fun f hf n hn hx hc => OddOrder13.no_odd_4360010655 hf hn hx hc
  refine addCase ?_ ?_
  · exact fun f hf n hn hx hc => OddOrder13.no_odd_4573403835 hf hn hx hc
  refine addCase ?_ ?_
  · exact fun f hf n hn hx hc => OddOrder13.no_odd_5562772215 hf hn hx hc
  refine addCase ?_ ?_
  · exact fun f hf n hn hx hc => OddOrder13.no_odd_6164152995 hf hn hx hc
  refine addCase ?_ ?_
  · exact fun f hf n hn hx hc => OddOrder13.no_odd_7040548515 hf hn hx hc
  refine addCase ?_ ?_
  · exact fun f hf n hn hx hc => OddOrder13.no_odd_9206871135 hf hn hx hc
  refine addCase ?_ ?_
  · exact fun f hf n hn hx hc => OddOrder13.no_odd_9489434955 hf hn hx hc
  refine addCase ?_ ?_
  · exact fun f hf n hn hx hc => OddOrder13.no_odd_12729071355 hf hn hx hc
  refine addCase ?_ ?_
  · exact fun f hf n hn hx hc => OddOrder13.no_odd_16240539315 hf hn hx hc
  refine addCase ?_ ?_
  · exact fun f hf n hn hx hc => OddOrder13.no_odd_19396293735 hf hn hx hc
  refine addCase ?_ ?_
  · exact fun f hf n hn hx hc => OddOrder13.no_odd_20253645555 hf hn hx hc
  refine addCase ?_ ?_
  · exact fun f hf n hn hx hc => OddOrder13.no_odd_23479723995 hf hn hx hc
  refine addCase ?_ ?_
  · exact fun f hf n hn hx hc => OddOrder13.no_odd_29928217935 hf hn hx hc
  refine addCase ?_ ?_
  · exact fun f hf n hn hx hc => OddOrder13.no_odd_33426748355 hf hn hx hc
  refine addCase ?_ ?_
  · exact fun f hf n hn hx hc => OddOrder13.no_odd_34550336535 hf hn hx hc
  refine addCase ?_ ?_
  · exact fun f hf n hn hx hc => OddOrder13.no_odd_36683176215 hf hn hx hc
  refine addCase ?_ ?_
  · exact fun f hf n hn hx hc => OddOrder13.no_odd_39056516499 hf hn hx hc
  refine addCase ?_ ?_
  · exact fun f hf n hn hx hc => OddOrder13.no_odd_40773286455 hf hn hx hc
  refine addCase ?_ ?_
  · exact fun f hf n hn hx hc => OddOrder13.no_odd_44081463855 hf hn hx hc
  refine addCase ?_ ?_
  · exact fun f hf n hn hx hc => OddOrder13.no_odd_45181209315 hf hn hx hc
  refine addCase ?_ ?_
  · exact fun f hf n hn hx hc => OddOrder13.no_odd_45614732163 hf hn hx hc
  refine addCase ?_ ?_
  · exact fun f hf n hn hx hc => OddOrder13.no_odd_47258506295 hf hn hx hc
  refine addCase ?_ ?_
  · exact fun f hf n hn hx hc => OddOrder13.no_odd_55217833671 hf hn hx hc
  refine addCase ?_ ?_
  · exact fun f hf n hn hx hc => OddOrder13.no_odd_57644991195 hf hn hx hc
  refine addCase ?_ ?_
  · exact fun f hf n hn hx hc => OddOrder13.no_odd_62577182955 hf hn hx hc
  refine addCase ?_ ?_
  · exact fun f hf n hn hx hc => OddOrder13.no_odd_63730679415 hf hn hx hc
  refine addCase ?_ ?_
  · exact fun f hf n hn hx hc => OddOrder13.no_odd_74754364503 hf hn hx hc
  refine addCase ?_ ?_
  · exact fun f hf n hn hx hc => OddOrder13.no_odd_77813366631 hf hn hx hc
  refine addCase ?_ ?_
  · exact fun f hf n hn hx hc => OddOrder13.no_odd_80617451915 hf hn hx hc
  refine addCase ?_ ?_
  · exact fun f hf n hn hx hc => OddOrder13.no_odd_85897872255 hf hn hx hc
  refine addCase ?_ ?_
  · exact fun f hf n hn hx hc => OddOrder13.no_odd_94195128027 hf hn hx hc
  refine addCase ?_ ?_
  · exact fun f hf n hn hx hc => OddOrder13.no_odd_95376258159 hf hn hx hc
  refine addCase ?_ ?_
  · exact fun f hf n hn hx hc => OddOrder13.no_odd_98335573215 hf hn hx hc
  refine addCase ?_ ?_
  · exact fun f hf n hn hx hc => OddOrder13.no_odd_101755940979 hf hn hx hc
  refine addCase ?_ ?_
  · exact fun f hf n hn hx hc => OddOrder13.no_odd_116037476555 hf hn hx hc
  refine addCase ?_ ?_
  · exact fun f hf n hn hx hc => OddOrder13.no_odd_132628711215 hf hn hx hc
  refine addCase ?_ ?_
  · exact fun f hf n hn hx hc => OddOrder13.no_odd_169215941895 hf hn hx hc
  refine addCase ?_ ?_
  · exact fun f hf n hn hx hc => OddOrder13.no_odd_195282582495 hf hn hx hc
  refine addCase ?_ ?_
  · exact fun f hf n hn hx hc => OddOrder13.no_odd_200428368595 hf hn hx hc
  refine addCase ?_ ?_
  · exact fun f hf n hn hx hc => OddOrder13.no_odd_212762422047 hf hn hx hc
  refine addCase ?_ ?_
  · exact fun f hf n hn hx hc => OddOrder13.no_odd_229449670835 hf hn hx hc
  refine addCase ?_ ?_
  · exact fun f hf n hn hx hc => OddOrder13.no_odd_255672490359 hf hn hx hc
  refine addCase ?_ ?_
  · exact fun f hf n hn hx hc => OddOrder13.no_odd_276089168355 hf hn hx hc
  refine addCase ?_ ?_
  · exact fun f hf n hn hx hc => OddOrder13.no_odd_314958864935 hf hn hx hc
  refine addCase ?_ ?_
  · exact fun f hf n hn hx hc => OddOrder13.no_odd_337306278855 hf hn hx hc
  refine addCase ?_ ?_
  · exact fun f hf n hn hx hc => OddOrder13.no_odd_530052723915 hf hn hx hc
  refine addCase ?_ ?_
  · exact fun f hf n hn hx hc => OddOrder13.no_odd_615891221715 hf hn hx hc
  refine addCase ?_ ?_
  · exact fun f hf n hn hx hc => OddOrder13.no_odd_658550353955 hf hn hx hc
  refine addCase ?_ ?_
  · exact fun f hf n hn hx hc => OddOrder13.no_odd_780128880839 hf hn hx hc
  refine addCase ?_ ?_
  · exact fun f hf n hn hx hc => OddOrder13.no_odd_981452462991 hf hn hx hc
  refine addCase ?_ ?_
  · exact fun f hf n hn hx hc => OddOrder13.no_odd_2982845720855 hf hn hx hc
  refine addCase ?_ ?_
  · exact fun f hf n hn hx hc => OddOrder13.no_odd_10141675450907 hf hn hx hc
  refine addCase ?_ ?_
  · exact fun f hf n hn hx hc => OddOrder13.no_odd_21732161680515 hf hn hx hc
  exact noCases

theorem exclude_additional (D : ℕ) (Q : Finset ℕ) (h : (D, Q) ∈ additionalOdd)
    (f : Pell.Solution₁ (D : ℤ)) (hf : Pell.IsFundamental f)
    (n : ℕ) (hn : Odd n) (hx : Odd (f^n).x)
    (hc : ∀ q ∈ Q, (q : ℤ) ∣ (f^n).y) : False :=
  cases_exclude_additional D Q h f hf n hn hx hc

private theorem cases_exclude_index_one : Each (fun D Q => ∀ (f : Pell.Solution₁ (D : ℤ)) (hf : Pell.IsFundamental f) (hx : Odd f.x)
    (hc : ∀ q ∈ Q, (q : ℤ) ∣ f.y)
    (hs : ∀ q : ℕ, q.Prime → q ≠ 2 → ¬ ((q : ℤ) ∣ (D : ℤ)) →
      (q : ℤ) ∣ f.y → q ∈ Q), False) indexOne := by
  unfold indexOne
  refine addCase ?_ ?_
  · exact fun f hf hx hc hs => Coverage.Order13.no_index_one_8720021310 hf hx hc hs
  refine addCase ?_ ?_
  · exact fun f hf hx hc hs => Coverage.Order13.no_index_one_26033221830 hf hx hc hs
  refine addCase ?_ ?_
  · exact fun f hf hx hc hs => Coverage.Order13.no_index_one_42671846217 hf hx hc hs
  refine addCase ?_ ?_
  · exact fun f hf hx hc hs => Coverage.Order13.no_index_one_43973155590 hf hx hc hs
  refine addCase ?_ ?_
  · exact fun f hf hx hc hs => Coverage.Order13.no_index_one_48186611265 hf hx hc hs
  refine addCase ?_ ?_
  · exact fun f hf hx hc hs => Coverage.Order13.no_index_one_70739424210 hf hx hc hs
  refine addCase ?_ ?_
  · exact fun f hf hx hc hs => Coverage.Order13.no_index_one_86092321315 hf hx hc hs
  refine addCase ?_ ?_
  · exact fun f hf hx hc hs => Coverage.Order13.no_index_one_124590607505 hf hx hc hs
  refine addCase ?_ ?_
  · exact fun f hf hx hc hs => Coverage.Order13.no_index_one_203511881958 hf hx hc hs
  refine addCase ?_ ?_
  · exact fun f hf hx hc hs => Coverage.Order13.no_index_one_485247629230 hf hx hc hs
  refine addCase ?_ ?_
  · exact fun f hf hx hc hs => Coverage.Order13.no_index_one_596569144171 hf hx hc hs
  refine addCase ?_ ?_
  · exact fun f hf hx hc hs => Coverage.Order13.no_index_one_754963433070 hf hx hc hs
  refine addCase ?_ ?_
  · exact fun f hf hx hc hs => Coverage.Order13.no_index_one_2668861960765 hf hx hc hs
  refine addCase ?_ ?_
  · exact fun f hf hx hc hs => Coverage.Order13.no_index_one_3900644404195 hf hx hc hs
  refine addCase ?_ ?_
  · exact fun f hf hx hc hs => Coverage.Order13.no_index_one_5245694198745 hf hx hc hs
  refine addCase ?_ ?_
  · exact fun f hf hx hc hs => Coverage.Order13.no_index_one_7244053893505 hf hx hc hs
  refine addCase ?_ ?_
  · exact fun f hf hx hc hs => Coverage.Order13.no_index_one_23403866425170 hf hx hc hs
  refine addCase ?_ ?_
  · exact fun f hf hx hc hs => Coverage.Order13.no_index_one_101416754509070 hf hx hc hs
  exact noCases

theorem exclude_index_one (D : ℕ) (Q : Finset ℕ) (h : (D, Q) ∈ indexOne)
    (f : Pell.Solution₁ (D : ℤ)) (hf : Pell.IsFundamental f) (hx : Odd f.x)
    (hc : ∀ q ∈ Q, (q : ℤ) ∣ f.y)
    (hs : ∀ q : ℕ, q.Prime → q ≠ 2 → ¬ ((q : ℤ) ∣ (D : ℤ)) →
      (q : ℤ) ∣ f.y → q ∈ Q) : False :=
  cases_exclude_index_one D Q h f hf hx hc hs

end PrimeComplete.PalomarPell
