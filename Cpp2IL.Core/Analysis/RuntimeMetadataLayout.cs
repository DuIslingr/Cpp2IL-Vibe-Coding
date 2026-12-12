using AssetRipper.Primitives;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

/// <summary>Offsets used to read native runtime metadata, never managed instance fields.</summary>
public readonly record struct RuntimeMetadataLayout(
    long InitializedFlag, long VTable, long MethodClass, long MethodRgctx,
    long ClassRgctx, long StaticFields)
{
    public static RuntimeMetadataLayout For(MethodAnalysisContext method)
        => For(method.AppContext.UnityVersion, method.AppContext.Binary.PointerSizeBytes);

    // Il2CppClass::typeHierarchyDepth (a byte) per verified profile; typeHierarchy stays at 0xC8 in both.
    // (fixpass bug 4) derived from the app, as BaseKeyFunctionAddresses.Find used to set it on a process-wide static (0x128 for Unity
    // 2019, else 0x120): the static kept the last app's value for the next run and was 0x120 until some app ran Find
    public static long HierarchyDepthOf(ApplicationAnalysisContext app) => app.UnityVersion.Major == 2019 ? 0x128 : 0x120;

    public static long HierarchyDepthOf(MethodAnalysisContext method) => HierarchyDepthOf(method.AppContext);

    // the native runtime layouts the version-gated passes were verified against: Unity 2018.4 (the fork's own target) and
    // (BDSP fork) Unity 2019.4 - Pokemon Brilliant Diamond 1.3.0, 2019.4.27f1, checked against its main.elf
    public static bool IsVerifiedProfile(UnityVersion version)
        => version.Major == 2018 && version.Minor == 4 || version.Major == 2019 && version.Minor == 4;

    // (BDSP fork) one of the verified 64-bit layouts below (not the unverified fallback): passes that used to require
    // VTable == 0x128 (2018.4) take this, and do their slot math from VTable as before
    public bool IsVerified64 => this == new RuntimeMetadataLayout(0x126, 0x128, 0x18, 0x30, 0xC0, 0xB8)
                                || this == new RuntimeMetadataLayout(0x12E, 0x130, 0x18, 0x30, 0xC0, 0xB8);

    public static RuntimeMetadataLayout For(UnityVersion version, int pointerSize)
    {
        // Verified against Unity 2018.4 headers and the matching ARM64 binary.
        // Do not extend this to other versions/architectures merely by subtracting offsets.
        if (pointerSize == 8 && version.Major == 2018 && version.Minor == 4)
            return new(0x126, 0x128, 0x18, 0x30, 0xC0, 0xB8);

        // (BDSP fork) Unity 2019.4 ARM64, verified on BDSP's main.elf: initialized +0x12E bit 0 (has_cctor +0x12F bit 1,
        // cctor_finished +0xE0), vtable +0x130 (16-byte VirtualInvokeData), MethodInfo klass +0x18 / rgctx +0x30, class rgctx
        // +0xC0, static_fields +0xB8; typeHierarchyDepth +0x128
        if (pointerSize == 8 && version.Major == 2019 && version.Minor == 4)
            return new(0x12E, 0x130, 0x18, 0x30, 0xC0, 0xB8);

        // Preserve upstream's existing layout assumptions outside the verified profile.
        return pointerSize == 4
            ? new(0xBD, 0xC0, 0x10, 0x1C, 0x60, 0x5C)
            : new(0x135, 0x138, 0x20, 0x38, 0xC0, 0xB8);
    }
}
